/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Games.ParitySmallProgressUB.Core
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jurdziński Small Progress Measures for Parity Games

Completeness, positional determinacy, combinatorial lifting-trace bounds (including existence of a
terminating strict lifting trace reaching `leastProgressMeasure`), and a 1-player Even
cycle-detection solver built atop `CslibFrontier.Algorithms.Games.ParitySmallProgressUB.Core`.

## Scope

* Attribution: M. Jurdziński (*Small Progress Measures for Solving Parity Games*, STACS 2000) and
  W. Zielonka (*Infinite games on finitely coloured graphs with applications to automata on
  infinite trees*, TCS 1998).
* Cost-model scope: All quantitative bounds in this module are purely combinatorial lattice-size
  and lifting-trace counts, **not** `WordRAM` or `MultiTapeTM` machine running-time theorems:
  - Lattice size: `G.maxRank = ∏ j, (oddCount G j + 1)` satisfies exact integer AM-GM, balanced
    discrete ceiling product, `(n + 1)^(d / 2)`, and universal `2^n` bounds (specializing to
    `n + 1` for `d ≤ 3`, covering Büchi and co-Büchi games).
  - Lifting-trace edge counts: `strictLiftEdgeWork` and `inEdgeTriggerWork` sum `outdeg` / `indeg`
    along any strictly increasing lifting trace (`StrictLiftTrace`), bounded by `|E| · G.maxRank`
    (and `|E| · (n + 1)` for `d ≤ 3`), and `exists_strictLiftTrace_eq_leastProgressMeasure` proves
    existence of a terminating trace from `⊥` reaching `leastProgressMeasure G`. These counts cover
    successful lifts only and do **not** charge the `⌊d / 2⌋`-coordinate tuple comparison /
    `progStep` cost per edge, the initial `|E|` worklist seeding pass, liftable-vertex scheduling
    or failed lift checks, or the `List.finRange n` vertex scans in `lift` and
    `leastProgressMeasure`.
  - 1-player Even cycle solver: `onePlayerEvenSolve` decides winning regions in 1-player Even
    parity games via backward reachability from bounded even-dominated cycles, proved correct in
    `onePlayerEvenSolve_iff_leastProgressMeasure` with **no** machine running-time bound.
  - Does **NOT** claim a quasipolynomial or strongly polynomial algorithm for general two-player
    parity games (`Parity ∈ P`).
-/

public section

namespace Cslib.Algorithms.Games.ParitySPM

open Finset

variable {n d : ℕ}

private theorem nat_add_one_mod (x m : ℕ) : (x % m + 1) % m = (x + 1) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-! #### Internal Zielonka Subgame Positional Determinacy -/

private def IsSubgame (G : ParityGame n d) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ S, ∃ w ∈ S, G.edge v w = true

private def IsValidSubStrategy (G : ParityGame n d) (S : Finset (Fin n)) (pl : Player)
    (σ : Fin n → Fin n) : Prop :=
  ∀ v ∈ S, G.owner v = pl → σ v ∈ S ∧ G.edge v (σ v) = true

private def IsValidSubPlay (G : ParityGame n d) (S : Finset (Fin n)) (π : ℕ → Fin n) : Prop :=
  (∀ t : ℕ, π t ∈ S) ∧ IsValidPlay G π

private def IsWinningSubStrategy (G : ParityGame n d) (S : Finset (Fin n)) (pl : Player)
    (σ : Fin n → Fin n) (W : Finset (Fin n)) : Prop :=
  IsValidSubStrategy G S pl σ ∧
    ∀ v₀ ∈ W, ∀ π : ℕ → Fin n, IsValidSubPlay G S π → π 0 = v₀ → ConformsTo G pl σ π →
      WinsPlay G pl π

private def attrStep (G : ParityGame n d) (S : Finset (Fin n)) (pl : Player)
    (X : Finset (Fin n)) : Finset (Fin n) :=
  X ∪ S.filter fun v =>
    (G.owner v = pl ∧ ∃ w ∈ X, G.edge v w = true) ∨
      (G.owner v ≠ pl ∧ ∀ w ∈ S, G.edge v w = true → w ∈ X)

private def attrLayer (G : ParityGame n d) (S : Finset (Fin n)) (pl : Player)
    (U : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => U ∩ S
  | k + 1 => attrStep G S pl (attrLayer G S pl U k)

private theorem attrLayer_subset_S {G : ParityGame n d} {S U : Finset (Fin n)} {pl : Player}
    (k : ℕ) : attrLayer G S pl U k ⊆ S := by
  induction k with
  | zero => exact Finset.inter_subset_right
  | succ k ih =>
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact ih h1
    · exact (Finset.mem_filter.mp h2).1

private theorem attrLayer_mono_le {G : ParityGame n d} {S U : Finset (Fin n)} {pl : Player}
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : attrLayer G S pl U k₁ ⊆ attrLayer G S pl U k₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih Finset.subset_union_left

private theorem attrLayer_fixed (G : ParityGame n d) (S : Finset (Fin n)) (pl : Player)
    (U : Finset (Fin n)) :
    attrStep G S pl (attrLayer G S pl U S.card) = attrLayer G S pl U S.card := by
  have hex : ∃ k ≤ S.card, attrLayer G S pl U k = attrLayer G S pl U (k + 1) := by
    by_contra hnone; push Not at hnone
    have hcard : ∀ k ≤ S.card + 1, k ≤ (attrLayer G S pl U k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hsub : attrLayer G S pl U k ⊆ attrLayer G S pl U (k + 1) :=
          attrLayer_mono_le (Nat.le_succ k)
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hnone k (by omega)⟩)
        have hih := ih (by omega); omega
    have h1 := hcard (S.card + 1) le_rfl
    have h2 := Finset.card_le_card
      (attrLayer_subset_S (G := G) (S := S) (U := U) (pl := pl) (S.card + 1))
    omega
  obtain ⟨k, hk, heq⟩ := hex
  have hstay : ∀ m : ℕ, attrLayer G S pl U (k + m) = attrLayer G S pl U k := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc]
      change attrStep G S pl (attrLayer G S pl U (k + m)) = attrLayer G S pl U k
      rw [ih]; exact heq.symm
  have hS := hstay (S.card - k)
  rw [Nat.add_sub_of_le hk] at hS
  rw [hS]; exact heq.symm

private theorem attrLayer_eq_of_ge {G : ParityGame n d} {S U : Finset (Fin n)} {pl : Player}
    {k : ℕ} (hk : S.card ≤ k) : attrLayer G S pl U k = attrLayer G S pl U S.card := by
  induction hk with
  | refl => rfl
  | step _ ih =>
    change attrStep G S pl (attrLayer G S pl U _) = _
    rw [ih, attrLayer_fixed]

private theorem card_sdiff_lt_of_nonempty {α : Type*} [DecidableEq α] {S T : Finset α}
    (hTS : T ⊆ S) (hTne : T.Nonempty) : (S \ T).card < S.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS]
  have hpos : 0 < T.card := Finset.card_pos.mpr hTne
  have hle : T.card ≤ S.card := Finset.card_le_card hTS
  omega

private def subAttr (G : ParityGame n d) (S : Finset (Fin n)) (pl : Player)
    (U : Finset (Fin n)) : Finset (Fin n) :=
  attrLayer G S pl U S.card

private theorem subAttr_reach_in_card {G : ParityGame n d} {S U : Finset (Fin n)} {pl : Player}
    {σA : Fin n → Fin n}
    (hσA_dec : ∀ v k, v ∈ attrLayer G S pl U (k + 1) → v ∉ attrLayer G S pl U k →
      G.owner v = pl → σA v ∈ attrLayer G S pl U k)
    {π : ℕ → Fin n} (hplay : IsValidSubPlay G S π)
    (hconf : ∀ t : ℕ, π t ∈ subAttr G S pl U \ U → G.owner (π t) = pl → π (t + 1) = σA (π t))
    (k t : ℕ) (ht : π t ∈ attrLayer G S pl U k) :
    ∃ m ≤ k, π (t + m) ∈ U ∧ ∀ j < m, π (t + j) ∈ subAttr G S pl U := by
  induction k generalizing t with
  | zero => exact ⟨0, le_rfl, (Finset.mem_inter.mp ht).1, fun j hj => by omega⟩
  | succ k ih =>
    by_cases htU : π t ∈ U
    · exact ⟨0, Nat.zero_le _, htU, fun j hj => by omega⟩
    · by_cases htk : π t ∈ attrLayer G S pl U k
      · obtain ⟨m, hm, hmU, hmj⟩ := ih t htk; exact ⟨m, by omega, hmU, hmj⟩
      · have hmemA : π t ∈ subAttr G S pl U := by
          rcases le_or_gt (k + 1) S.card with hle | hgt
          · exact attrLayer_mono_le hle ht
          · rwa [subAttr, ← attrLayer_eq_of_ge (le_of_lt hgt)]
        have hnext : π (t + 1) ∈ attrLayer G S pl U k := by
          by_cases hown : G.owner (π t) = pl
          · rw [hconf t (Finset.mem_sdiff.mpr ⟨hmemA, htU⟩) hown]
            exact hσA_dec (π t) k ht htk hown
          · rcases Finset.mem_union.mp ht with hprev | hfilt
            · exact absurd hprev htk
            · rcases (Finset.mem_filter.mp hfilt).2 with ⟨h1, _⟩ | ⟨_, hall⟩
              · exact absurd h1 hown
              · exact hall (π (t + 1)) (hplay.1 (t + 1)) (hplay.2 t)
        obtain ⟨m, hm, hmU, hmj⟩ := ih (t + 1) hnext
        refine ⟨m + 1, by omega, ?_, fun j hj => ?_⟩
        · have : t + (m + 1) = t + 1 + m := by omega
          rw [this]; exact hmU
        · cases j with
          | zero => simpa only [add_zero] using hmemA
          | succ j' =>
            have : t + (j' + 1) = t + 1 + j' := by omega
            rw [this]; exact hmj j' (by omega)

private theorem subAttr_properties {G : ParityGame n d} {S U : Finset (Fin n)} {pl : Player}
    (hS : IsSubgame G S) (hUS : U ⊆ S) :
    let A := subAttr G S pl U
    U ⊆ A ∧ A ⊆ S ∧ IsSubgame G (S \ A) ∧
      (∀ v ∈ S \ A, G.owner v = pl → ∀ w ∈ S, G.edge v w = true → w ∈ S \ A) ∧
      ∃ σA : Fin n → Fin n,
        IsValidSubStrategy G S pl σA ∧
        (∀ π : ℕ → Fin n, IsValidSubPlay G S π → π 0 ∈ A →
          (∀ t : ℕ, π t ∈ A \ U → G.owner (π t) = pl → π (t + 1) = σA (π t)) →
          ∃ k ≤ S.card, π k ∈ U ∧ ∀ j < k, π j ∈ A) := by
  classical
  let A := subAttr G S pl U
  have hfix : attrStep G S pl A = A := attrLayer_fixed G S pl U
  have hUA : U ⊆ A := Subset.trans (fun v hv => Finset.mem_inter.mpr ⟨hv, hUS hv⟩)
    (attrLayer_mono_le (Nat.zero_le S.card))
  have hAS : A ⊆ S := attrLayer_subset_S S.card
  have hpl_closed : ∀ v ∈ S \ A, G.owner v = pl → ∀ w ∈ S, G.edge v w = true → w ∈ S \ A := by
    intro v hv hown w hw hvw
    refine Finset.mem_sdiff.mpr ⟨hw, fun hwA => (Finset.mem_sdiff.mp hv).2 ?_⟩
    rw [← hfix]
    exact Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, Or.inl ⟨hown, w, hwA, hvw⟩⟩)
  have hsub : IsSubgame G (S \ A) := by
    intro v hv
    have hvS := (Finset.mem_sdiff.mp hv).1
    by_cases hown : G.owner v = pl
    · obtain ⟨w, hwS, hvw⟩ := hS v hvS
      exact ⟨w, hpl_closed v hv hown w hwS hvw, hvw⟩
    · by_contra hnone; push Not at hnone
      have hvA : v ∈ A := by
        rw [← hfix]
        refine Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hvS, Or.inr ⟨hown, fun w hwS hvw => ?_⟩⟩)
        by_contra hwNA
        exact absurd hvw (hnone w (Finset.mem_sdiff.mpr ⟨hwS, hwNA⟩))
      exact (Finset.mem_sdiff.mp hv).2 hvA
  have hlayer_choice : ∀ v : Fin n, ∃ w : Fin n,
      (v ∈ S → w ∈ S ∧ G.edge v w = true) ∧
      (∀ k : ℕ, v ∈ attrLayer G S pl U (k + 1) → v ∉ attrLayer G S pl U k → G.owner v = pl →
        w ∈ attrLayer G S pl U k) := by
    intro v
    by_cases hvS : v ∈ S
    · by_cases hexk : ∃ k : ℕ, v ∈ attrLayer G S pl U (k + 1) ∧ v ∉ attrLayer G S pl U k ∧
          G.owner v = pl
      · let k := Nat.find hexk
        have hk := Nat.find_spec hexk
        rcases Finset.mem_union.mp hk.1 with hprev | hfilt
        · exact absurd hprev hk.2.1
        · rcases (Finset.mem_filter.mp hfilt).2 with ⟨_, w, hw, hvw⟩ | ⟨hne, _⟩
          · refine ⟨w, fun _ => ⟨attrLayer_subset_S k hw, hvw⟩, fun k' hk'1 hk'0 _ => ?_⟩
            exact attrLayer_mono_le (Nat.find_min' hexk ⟨hk'1, hk'0, hk.2.2⟩) hw
          · exact absurd hk.2.2 hne
      · obtain ⟨w, hwS, hvw⟩ := hS v hvS
        exact ⟨w, fun _ => ⟨hwS, hvw⟩, fun k hk1 hk0 hown => absurd ⟨k, hk1, hk0, hown⟩ hexk⟩
    · exact ⟨v, fun h => absurd h hvS, fun k hk1 _ _ => absurd (attrLayer_subset_S (k + 1) hk1) hvS⟩
  choose σA hσA_valid hσA_dec using hlayer_choice
  refine ⟨hUA, hAS, hsub, hpl_closed, σA, fun v hv _ => hσA_valid v hv, fun π hplay hπ0 hconf => ?_⟩
  simpa only [zero_add] using subAttr_reach_in_card hσA_dec hplay hconf S.card 0 hπ0

private theorem winningSubStrategy_closed {G : ParityGame n d} {S W : Finset (Fin n)}
    {pl : Player} {σpl σopp : Fin n → Fin n} (hWS : W ⊆ S)
    (hpl : IsWinningSubStrategy G S pl σpl W)
    (hopp : IsWinningSubStrategy G S pl.other σopp (S \ W)) :
    ∀ v ∈ W, ∀ w ∈ S, G.edge v w = true → (G.owner v = pl → w = σpl v) → w ∈ W := by
  intro v hv w hwS hvw hconf
  by_contra hwNW
  have hwOpp : w ∈ S \ W := Finset.mem_sdiff.mpr ⟨hwS, hwNW⟩
  let σE := match pl with | .even => σpl | .odd => σopp
  let σO := match pl with | .even => σopp | .odd => σpl
  have hvalidE : IsValidSubStrategy G S .even σE := by cases pl <;> [exact hpl.1; exact hopp.1]
  have hvalidO : IsValidSubStrategy G S .odd σO := by cases pl <;> [exact hopp.1; exact hpl.1]
  let tail : ℕ → Fin n := inducedPlay G σE σO w
  have htail_in : ∀ t : ℕ, tail t ∈ S := by
    intro t
    induction t with
    | zero => exact hwS
    | succ t ih =>
      simp only [tail, inducedPlay]
      cases hown : G.owner (inducedPlay G σE σO w t)
      · exact (hvalidE _ ih hown).1
      · exact (hvalidO _ ih hown).1
  have htail_play : IsValidSubPlay G S tail := ⟨htail_in, fun t => by
    simp only [tail, inducedPlay]
    cases hown : G.owner (inducedPlay G σE σO w t)
    · exact (hvalidE _ (htail_in t) hown).2
    · exact (hvalidO _ (htail_in t) hown).2⟩
  have htail_conf_opp : ConformsTo G pl.other σopp tail := by
    cases pl
    · exact inducedPlay_conforms_odd G σpl σopp w
    · exact inducedPlay_conforms_even G σopp σpl w
  have htail_conf_pl : ConformsTo G pl σpl tail := by
    cases pl
    · exact inducedPlay_conforms_even G σpl σopp w
    · exact inducedPlay_conforms_odd G σopp σpl w
  let π : ℕ → Fin n := fun t => match t with | 0 => v | k + 1 => tail k
  have hπ_play : IsValidSubPlay G S π :=
    ⟨fun t => by cases t with | zero => exact hWS hv | succ k => exact htail_in k,
     fun t => by cases t with | zero => exact hvw | succ k => exact htail_play.2 k⟩
  have hπ_conf : ConformsTo G pl σpl π := fun t hown => by
    cases t with | zero => exact hconf hown | succ k => exact htail_conf_pl k hown
  have hwin_pl : WinsPlay G pl π := hpl.2 v hv π hπ_play rfl hπ_conf
  have hwin_opp : WinsPlay G pl.other tail := hopp.2 w hwOpp tail htail_play rfl htail_conf_opp
  have hwin_pl_tail : WinsPlay G pl tail := by
    have hshift := (winsPlay_shift_iff (G := G) (pl := pl) (π := π) 1).mpr hwin_pl
    simpa only [π, Nat.add_comm 1] using hshift
  exact (winsPlay_other_iff_not G pl tail).mp hwin_opp hwin_pl_tail

private theorem exists_max_prio_slice (G : ParityGame n d) {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∃ vmax ∈ S, (∀ v ∈ S, G.prio v ≤ G.prio vmax) ∧
      (S.filter fun v => G.prio v = G.prio vmax).Nonempty := by
  obtain ⟨vmax, hvmaxS, hmax⟩ := Finset.exists_max_image S G.prio hS
  exact ⟨vmax, hvmaxS, hmax, ⟨vmax, Finset.mem_filter.mpr ⟨hvmaxS, rfl⟩⟩⟩

private theorem zielonka_pl_wins_all {G : ParityGame n d} {S U A : Finset (Fin n)}
    {pmax : Fin d} {pl : Player} {σA σpl₁ : Fin n → Fin n}
    (hmax : ∀ v ∈ S, G.prio v ≤ pmax)
    (hU : U = S.filter fun v => G.prio v = pmax)
    (hpl_win_pmax : ∀ π : ℕ → Fin n, IsDominantPrio G π pmax → WinsPlay G pl π)
    (hσA_valid : IsValidSubStrategy G S pl σA)
    (hσA_reach : ∀ π : ℕ → Fin n, IsValidSubPlay G S π → π 0 ∈ A →
      (∀ t : ℕ, π t ∈ A \ U → G.owner (π t) = pl → π (t + 1) = σA (π t)) →
      ∃ k ≤ S.card, π k ∈ U ∧ ∀ j < k, π j ∈ A)
    (hWpl1_win : IsWinningSubStrategy G (S \ A) pl σpl₁ (S \ A)) :
    IsWinningSubStrategy G S pl (fun v => if v ∈ S \ A then σpl₁ v else σA v) S := by
  let S₁ := S \ A
  refine ⟨fun v hvS hown => ?_, fun _ _ π hplay _ hconf => ?_⟩
  · dsimp only; split_ifs with hv1
    · obtain ⟨hw1, hvw⟩ := hWpl1_win.1 v hv1 hown
      exact ⟨(Finset.mem_sdiff.mp hw1).1, hvw⟩
    · exact hσA_valid v hvS hown
  · by_cases hinfU : ∀ T : ℕ, ∃ t ≥ T, π t ∈ U
    · refine hpl_win_pmax π ⟨fun T => ?_, 0, fun t _ => hmax (π t) (hplay.1 t)⟩
      obtain ⟨t, ht, htU⟩ := hinfU T
      rw [hU] at htU
      exact ⟨t, ht, (Finset.mem_filter.mp htU).2⟩
    · push Not at hinfU
      obtain ⟨T, hT⟩ := hinfU
      have hstay1 : ∀ t ≥ T, π t ∈ S₁ := fun t ht =>
        Finset.mem_sdiff.mpr ⟨hplay.1 t, fun htA => by
          let π' : ℕ → Fin n := fun k => π (t + k)
          have hplay' : IsValidSubPlay G S π' :=
            ⟨fun k => hplay.1 (t + k), fun k => hplay.2 (t + k)⟩
          have hconfA : ∀ k : ℕ, π' k ∈ A \ U → G.owner (π' k) = pl →
              π' (k + 1) = σA (π' k) := fun k hk hown => by
            have hkN1 : π' k ∉ S \ A := fun h1 =>
              (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp hk).1
            have hadd : t + (k + 1) = t + k + 1 := by omega
            simpa only [π', hadd, hkN1, ↓reduceIte] using hconf (t + k) hown
          obtain ⟨k, _, hkU, _⟩ := hσA_reach π' hplay' htA hconfA
          exact hT (t + k) (by omega) hkU⟩
      let πT : ℕ → Fin n := fun k => π (T + k)
      have hplayT : IsValidSubPlay G S₁ πT :=
        ⟨fun k => hstay1 (T + k) (by omega), fun k => hplay.2 (T + k)⟩
      have hconfT : ConformsTo G pl σpl₁ πT := fun k hown => by
        have hk1 : πT k ∈ S \ A := hstay1 (T + k) (by omega)
        have hadd : T + (k + 1) = T + k + 1 := by omega
        simpa only [πT, hadd, hk1, ↓reduceIte] using hconf (T + k) hown
      exact (winsPlay_shift_iff (G := G) (pl := pl) (π := π) T).mp
        (hWpl1_win.2 (πT 0) (hstay1 T le_rfl) πT hplayT rfl hconfT)

private theorem zielonka_opp_attr_trap {G : ParityGame n d} {S A Wpl₁ B : Finset (Fin n)}
    {pl : Player} {σpl₁ σopp₁ σB : Fin n → Fin n}
    (hpl_closed1 : ∀ v ∈ S \ A, G.owner v = pl → ∀ w ∈ S, G.edge v w = true → w ∈ S \ A)
    (hWpl1_sub : Wpl₁ ⊆ S \ A)
    (hWpl1_win : IsWinningSubStrategy G (S \ A) pl σpl₁ Wpl₁)
    (hWopp1_win : IsWinningSubStrategy G (S \ A) pl.other σopp₁ ((S \ A) \ Wpl₁))
    (hWB : (S \ A) \ Wpl₁ ⊆ B)
    (hσB_valid : IsValidSubStrategy G S pl.other σB)
    (hσB_reach : ∀ π : ℕ → Fin n, IsValidSubPlay G S π → π 0 ∈ B →
      (∀ t : ℕ, π t ∈ B \ ((S \ A) \ Wpl₁) → G.owner (π t) = pl.other → π (t + 1) = σB (π t)) →
      ∃ k ≤ S.card, π k ∈ (S \ A) \ Wpl₁ ∧ ∀ j < k, π j ∈ B) :
    let σoppB : Fin n → Fin n := fun v => if v ∈ (S \ A) \ Wpl₁ then σopp₁ v else σB v
    IsValidSubStrategy G S pl.other σoppB ∧
      ∀ π : ℕ → Fin n, IsValidSubPlay G S π → π 0 ∈ B →
        (∀ t : ℕ, π t ∈ B → G.owner (π t) = pl.other → π (t + 1) = σoppB (π t)) →
        WinsPlay G pl.other π := by
  let S₁ := S \ A
  let Wopp₁ := S₁ \ Wpl₁
  let σoppB : Fin n → Fin n := fun v => if v ∈ Wopp₁ then σopp₁ v else σB v
  have hvalid : IsValidSubStrategy G S pl.other σoppB := fun v hvS hown => by
    simp only [σoppB]; split_ifs with hvW
    · obtain ⟨hw1, hvw⟩ := hWopp1_win.1 v (Finset.mem_sdiff.mp hvW).1 hown
      exact ⟨(Finset.mem_sdiff.mp hw1).1, hvw⟩
    · exact hσB_valid v hvS hown
  have hWopp1_trap : ∀ v ∈ Wopp₁, ∀ w ∈ S, G.edge v w = true →
      (G.owner v = pl.other → w = σopp₁ v) → w ∈ Wopp₁ := by
    intro v hv w hwS hvw hconf
    have hv1 : v ∈ S₁ := (Finset.mem_sdiff.mp hv).1
    have hw1 : w ∈ S₁ := by
      by_cases hown : G.owner v = pl
      · exact hpl_closed1 v hv1 hown w hwS hvw
      · have hown' : G.owner v = pl.other := by
          cases h1 : G.owner v <;> cases h2 : pl <;> simp_all [Player.other]
        rw [hconf hown']; exact (hWopp1_win.1 v hv1 hown').1
    have hpl1' : IsWinningSubStrategy G S₁ pl.other.other σpl₁ (S₁ \ Wopp₁) := by
      rw [Player.other_other pl, Finset.sdiff_sdiff_eq_self hWpl1_sub]
      exact hWpl1_win
    exact winningSubStrategy_closed Finset.sdiff_subset hWopp1_win hpl1' v hv w hw1 hvw hconf
  refine ⟨hvalid, fun π hplay hπ0 hconf => ?_⟩
  obtain ⟨k, _, hkW, _⟩ := hσB_reach π hplay hπ0 fun t ht hown => by
    simpa only [σoppB, (Finset.mem_sdiff.mp ht).2, ↓reduceIte] using
      hconf t (Finset.mem_sdiff.mp ht).1 hown
  have hgeW : ∀ r : ℕ, π (k + r) ∈ Wopp₁ := by
    intro r
    induction r with
    | zero => simpa only [add_zero] using hkW
    | succ r ih =>
      refine hWopp1_trap (π (k + r)) ih (π (k + r + 1)) (hplay.1 _) (hplay.2 _) fun hown => ?_
      have ih' : π (k + r) ∈ (S \ A) \ Wpl₁ := ih
      simpa only [σoppB, ih', ↓reduceIte] using hconf (k + r) (hWB ih) hown
  let πk : ℕ → Fin n := fun r => π (k + r)
  have hplayk : IsValidSubPlay G S₁ πk :=
    ⟨fun r => (Finset.mem_sdiff.mp (hgeW r)).1, fun r => hplay.2 (k + r)⟩
  have hconfk : ConformsTo G pl.other σopp₁ πk := fun r hown => by
    have hadd : k + (r + 1) = k + r + 1 := by omega
    have hr' : π (k + r) ∈ (S \ A) \ Wpl₁ := hgeW r
    simpa only [πk, hadd, σoppB, hr', ↓reduceIte] using hconf (k + r) (hWB (hgeW r)) hown
  exact (winsPlay_shift_iff (G := G) (pl := pl.other) (π := π) k).mp
    (hWopp1_win.2 (πk 0) (hgeW 0) πk hplayk rfl hconfk)

private theorem zielonka_combine_s2 {G : ParityGame n d} {S B Wpl₂ : Finset (Fin n)}
    {pl : Player} {σ_fallback σoppB σpl₂ σopp₂ : Fin n → Fin n}
    (hσ_fallback : ∀ v, v ∈ S → σ_fallback v ∈ S ∧ G.edge v (σ_fallback v) = true)
    (hopp_closed2 : ∀ v ∈ S \ B, G.owner v = pl.other → ∀ w ∈ S, G.edge v w = true → w ∈ S \ B)
    (hσoppB_valid : IsValidSubStrategy G S pl.other σoppB)
    (hB_trap : ∀ π : ℕ → Fin n, IsValidSubPlay G S π → π 0 ∈ B →
      (∀ t : ℕ, π t ∈ B → G.owner (π t) = pl.other → π (t + 1) = σoppB (π t)) →
      WinsPlay G pl.other π)
    (hWpl2_sub : Wpl₂ ⊆ S \ B)
    (hWpl2_win : IsWinningSubStrategy G (S \ B) pl σpl₂ Wpl₂)
    (hWopp2_win : IsWinningSubStrategy G (S \ B) pl.other σopp₂ ((S \ B) \ Wpl₂)) :
    IsWinningSubStrategy G S pl (fun v => if v ∈ S \ B then σpl₂ v else σ_fallback v) Wpl₂ ∧
      IsWinningSubStrategy G S pl.other
        (fun v => if v ∈ B then σoppB v else σopp₂ v) (S \ Wpl₂) := by
  let S₂ := S \ B
  have hWpl2_trap : ∀ v ∈ Wpl₂, ∀ w ∈ S, G.edge v w = true →
      (G.owner v = pl → w = σpl₂ v) → w ∈ Wpl₂ := by
    intro v hv w hwS hvw hconf
    have hv2 : v ∈ S₂ := hWpl2_sub hv
    have hw2 : w ∈ S₂ := by
      by_cases hown : G.owner v = pl.other
      · exact hopp_closed2 v hv2 hown w hwS hvw
      · have hown' : G.owner v = pl := by
          cases h1 : G.owner v <;> cases h2 : pl <;> simp_all [Player.other]
        rw [hconf hown']; exact (hWpl2_win.1 v hv2 hown').1
    exact winningSubStrategy_closed hWpl2_sub hWpl2_win hWopp2_win v hv w hw2 hvw hconf
  refine ⟨⟨fun v hvS hown => ?_, fun v₀ hv₀ π hplay hπ0 hconf => ?_⟩,
    ⟨fun v hvS hown => ?_, fun v₀ hv₀ π hplay hπ0 hconf => ?_⟩⟩
  · dsimp only; split_ifs with hv2
    · obtain ⟨hw2, hvw⟩ := hWpl2_win.1 v hv2 hown
      exact ⟨(Finset.mem_sdiff.mp hw2).1, hvw⟩
    · exact hσ_fallback v hvS
  · have hstay : ∀ t : ℕ, π t ∈ Wpl₂ := fun t => by
      induction t with
      | zero => simpa only [hπ0] using hv₀
      | succ t ih =>
        refine hWpl2_trap (π t) ih (π (t + 1)) (hplay.1 _) (hplay.2 t) fun hown => ?_
        simpa only [hWpl2_sub ih, ↓reduceIte] using hconf t hown
    refine hWpl2_win.2 v₀ hv₀ π ⟨fun t => hWpl2_sub (hstay t), hplay.2⟩ hπ0 fun t hown => ?_
    simpa only [hWpl2_sub (hstay t), ↓reduceIte] using hconf t hown
  · dsimp only; split_ifs with hvB
    · exact hσoppB_valid v hvS hown
    · obtain ⟨hw2, hvw⟩ := hWopp2_win.1 v (Finset.mem_sdiff.mpr ⟨hvS, hvB⟩) hown
      exact ⟨(Finset.mem_sdiff.mp hw2).1, hvw⟩
  · by_cases henter : ∃ T : ℕ, π T ∈ B
    · obtain ⟨T, hTB⟩ := henter
      let πT : ℕ → Fin n := fun k => π (T + k)
      have hwinT := hB_trap πT ⟨fun k => hplay.1 (T + k), fun k => hplay.2 (T + k)⟩ hTB
        fun k hkB hown => by
          have hadd : T + (k + 1) = T + k + 1 := by omega
          simpa only [πT, hadd, hkB, ↓reduceIte] using hconf (T + k) hown
      exact (winsPlay_shift_iff (G := G) (pl := pl.other) (π := π) T).mp hwinT
    · push Not at henter
      have hv0_Wopp2 : v₀ ∈ S₂ \ Wpl₂ := Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv₀).1, hπ0 ▸ henter 0⟩,
          (Finset.mem_sdiff.mp hv₀).2⟩
      exact hWopp2_win.2 v₀ hv0_Wopp2 π
        ⟨fun t => Finset.mem_sdiff.mpr ⟨hplay.1 t, henter t⟩, hplay.2⟩ hπ0
        (fun t hown => by simpa only [henter t, ↓reduceIte] using hconf t hown)

private theorem subgame_positional_determinacy (G : ParityGame n d) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card ≤ m → IsSubgame G S →
      ∃ (W : Finset (Fin n)) (σE σO : Fin n → Fin n),
        W ⊆ S ∧
        IsWinningSubStrategy G S .even σE W ∧
        IsWinningSubStrategy G S .odd σO (S \ W) := by
  classical
  have emptyCase : ∃ (W : Finset (Fin n)) (σE σO : Fin n → Fin n),
      W ⊆ ∅ ∧ IsWinningSubStrategy G ∅ .even σE W ∧ IsWinningSubStrategy G ∅ .odd σO (∅ \ W) :=
    ⟨∅, id, id, Subset.rfl,
      ⟨fun _ hv => absurd hv (notMem_empty _), fun _ hv => absurd hv (notMem_empty _)⟩,
      ⟨fun _ hv => absurd hv (notMem_empty _), fun _ hv => absurd hv (notMem_empty _)⟩⟩
  intro m
  induction m with
  | zero =>
    intro S hcard _
    exact (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)) ▸ emptyCase
  | succ m ih =>
    intro S hcard hS
    by_cases hemp : S = ∅
    · exact hemp ▸ emptyCase
    · obtain ⟨vmax, _, hmax, hUne⟩ :=
        exists_max_prio_slice G (Finset.ne_empty_iff_nonempty.mp hemp)
      let pmax := G.prio vmax
      let U : Finset (Fin n) := S.filter fun v => G.prio v = pmax
      let pl : Player := if Even pmax.val then .even else .odd
      have hpl_win_pmax : ∀ π : ℕ → Fin n, IsDominantPrio G π pmax → WinsPlay G pl π := by
        intro π hdom
        by_cases hev : Even pmax.val
        · simp only [pl, hev, ↓reduceIte, WinsPlay, EvenWinsPlay]; exact ⟨pmax, hev, hdom⟩
        · simp only [pl, hev, ↓reduceIte, WinsPlay, OddWinsPlay]
          exact ⟨pmax, Nat.not_even_iff_odd.mp hev, hdom⟩
      have ih_pl : ∀ T : Finset (Fin n), T.card ≤ m → IsSubgame G T →
          ∃ (Wpl : Finset (Fin n)) (σpl σopp : Fin n → Fin n),
            Wpl ⊆ T ∧ IsWinningSubStrategy G T pl σpl Wpl ∧
            IsWinningSubStrategy G T pl.other σopp (T \ Wpl) := fun T hTc hTs => by
        obtain ⟨WE, σE, σO, hWET, hE, hO⟩ := ih T hTc hTs
        cases hpl : pl
        · exact ⟨WE, σE, σO, hWET, hE, by simpa only [hpl, Player.other] using hO⟩
        · exact ⟨T \ WE, σO, σE, Finset.sdiff_subset, hO, by
            simpa only [hpl, Player.other, Finset.sdiff_sdiff_eq_self hWET] using hE⟩
      have repack : ∀ (Wpl : Finset (Fin n)) (σpl σopp : Fin n → Fin n), Wpl ⊆ S →
          IsWinningSubStrategy G S pl σpl Wpl → IsWinningSubStrategy G S pl.other σopp (S \ Wpl) →
          ∃ (W : Finset (Fin n)) (σE σO : Fin n → Fin n),
            W ⊆ S ∧ IsWinningSubStrategy G S .even σE W ∧
            IsWinningSubStrategy G S .odd σO (S \ W) := fun Wpl σpl σopp hW h1 h2 => by
        cases hpl : pl
        · exact ⟨Wpl, σpl, σopp, hW, hpl ▸ h1, by simpa only [hpl, Player.other] using h2⟩
        · exact ⟨S \ Wpl, σopp, σpl, Finset.sdiff_subset,
            by simpa only [hpl, Player.other] using h2,
            by simpa only [hpl, Finset.sdiff_sdiff_eq_self hW] using h1⟩
      have hex_fallback : ∀ v : Fin n, ∃ w : Fin n, v ∈ S → w ∈ S ∧ G.edge v w = true := fun v =>
        if hvS : v ∈ S then let ⟨w, hwS, hvw⟩ := hS v hvS; ⟨w, fun _ => ⟨hwS, hvw⟩⟩
        else ⟨v, fun h => absurd h hvS⟩
      choose σ_fallback hσ_fallback using hex_fallback
      obtain ⟨hUA, hAS, hsub1, hpl_closed1, σA, hσA_valid, hσA_reach⟩ :=
        subAttr_properties (pl := pl) hS (Finset.filter_subset (fun v => G.prio v = pmax) S)
      let A := subAttr G S pl U
      let S₁ := S \ A
      have hS1_card : S₁.card ≤ m := Nat.le_of_lt_succ
        (lt_of_lt_of_le (card_sdiff_lt_of_nonempty hAS (hUne.mono hUA)) hcard)
      obtain ⟨Wpl₁, σpl₁, σopp₁, hWpl1_sub, hWpl1_win, hWopp1_win⟩ := ih_pl S₁ hS1_card hsub1
      by_cases hWopp1_empty : S₁ \ Wpl₁ = ∅
      · have hWpl1_eq : Wpl₁ = S₁ := Finset.ext fun v =>
          ⟨fun hv => hWpl1_sub hv, fun hv => by_contra fun hvN =>
            Finset.notMem_empty v (hWopp1_empty ▸ Finset.mem_sdiff.mpr ⟨hv, hvN⟩)⟩
        exact repack S _ σ_fallback Subset.rfl
          (zielonka_pl_wins_all hmax rfl hpl_win_pmax hσA_valid hσA_reach (hWpl1_eq ▸ hWpl1_win))
          (by rw [Finset.sdiff_self]
              exact ⟨fun v hvS _ => hσ_fallback v hvS, fun _ hv => absurd hv (notMem_empty _)⟩)
      · have hWopp1_ne : (S₁ \ Wpl₁).Nonempty := Finset.ne_empty_iff_nonempty.mp hWopp1_empty
        obtain ⟨hWB, hBS, hsub2, hopp_closed2, σB, hσB_valid, hσB_reach⟩ :=
          subAttr_properties (pl := pl.other) hS
            (Subset.trans Finset.sdiff_subset Finset.sdiff_subset)
        let B := subAttr G S pl.other (S₁ \ Wpl₁)
        have hS2_card : (S \ B).card ≤ m := Nat.le_of_lt_succ
          (lt_of_lt_of_le (card_sdiff_lt_of_nonempty hBS (hWopp1_ne.mono hWB)) hcard)
        obtain ⟨hσoppB_valid, hB_trap⟩ :=
          zielonka_opp_attr_trap hpl_closed1 hWpl1_sub hWpl1_win hWopp1_win hWB hσB_valid hσB_reach
        obtain ⟨Wpl₂, σpl₂, σopp₂, hWpl2_sub, hWpl2_win, hWopp2_win⟩ := ih_pl (S \ B) hS2_card hsub2
        obtain ⟨hpl_win, hopp_win⟩ := zielonka_combine_s2 hσ_fallback hopp_closed2 hσoppB_valid
          hB_trap hWpl2_sub hWpl2_win hWopp2_win
        exact repack Wpl₂ _ _ (Subset.trans hWpl2_sub Finset.sdiff_subset) hpl_win hopp_win

/-! #### Internal 1-Player Graph Progress Measure Construction (Jurdziński's Lemma) -/

private inductive ReachIn (S : Finset (Fin n)) (E : Fin n → Fin n → Bool) :
    Fin n → Fin n → Prop
  | refl {u : Fin n} (hu : u ∈ S) : ReachIn S E u u
  | step {u v w : Fin n} (hu : u ∈ S) (hv : v ∈ S) (huv : E u v = true)
      (hvw : ReachIn S E v w) : ReachIn S E u w

private theorem reachIn_to_walk {S : Finset (Fin n)} {E : Fin n → Fin n → Bool}
    {u v : Fin n} (h : ReachIn S E u v) :
    ∃ (L : ℕ) (f : ℕ → Fin n), f 0 = u ∧ f L = v ∧ (∀ k ≤ L, f k ∈ S) ∧
      (∀ k < L, E (f k) (f (k + 1)) = true) := by
  induction h with
  | refl hu =>
    exact ⟨0, fun _ => _, rfl, rfl, fun k hk => by simpa only [Nat.le_zero.mp hk] using hu,
      fun k hk => by omega⟩
  | @step u v w hu _ huv _ ih =>
    obtain ⟨L, f, hf0, hfL, hfS, hfE⟩ := ih
    refine ⟨L + 1, fun k => match k with | 0 => u | r + 1 => f r, rfl, hfL,
      fun k hk => by cases k with | zero => exact hu | succ r => exact hfS r (by omega),
      fun k hk => by
        cases k with
        | zero => simpa only [hf0] using huv
        | succ r => exact hfE r (by omega)⟩

private theorem no_self_cycle_in_S {G : ParityGame n d} {S : Finset (Fin n)}
    {E : Fin n → Fin n → Bool} {pmax : Fin d}
    (hmax : ∀ v ∈ S, G.prio v ≤ pmax) (hodd : Odd pmax.val)
    (heven_paths : ∀ π : ℕ → Fin n, (∀ t, π t ∈ S) → (∀ t, E (π t) (π (t + 1)) = true) →
      EvenWinsPlay G π)
    {v w : Fin n} (hv : v ∈ S) (hpv : G.prio v = pmax) (hvw : E v w = true) :
    ¬ ReachIn S E w v := by
  intro hreach
  obtain ⟨L, f, hf0, hfL, hfS, hfE⟩ := reachIn_to_walk hreach
  let m := L + 1
  have hm : 0 < m := Nat.succ_pos L
  let cyc : ℕ → Fin n := fun k => if k = 0 then v else f (k - 1)
  let π : ℕ → Fin n := fun t => cyc (t % m)
  have hπS : ∀ t : ℕ, π t ∈ S := fun t => by
    have hlt := Nat.mod_lt t hm
    simp only [π, cyc]; split_ifs with h0
    · exact hv
    · exact hfS (t % m - 1) (by omega)
  have hπE : ∀ t : ℕ, E (π t) (π (t + 1)) = true := fun t => by
    have hlt := Nat.mod_lt t hm
    simp only [π]
    by_cases hlast : t % m = L
    · have hnext : (t + 1) % m = 0 := by rw [← nat_add_one_mod, hlast, Nat.mod_self]
      rw [hlast, hnext]; simp only [cyc, ↓reduceIte]
      cases L with
      | zero =>
        simp only [↓reduceIte]; have hveq : v = w := hfL.symm.trans hf0
        simpa only [← hveq] using hvw
      | succ L' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        simpa only [hfL] using hfE L' (Nat.lt_succ_self L')
    · have hnext : (t + 1) % m = t % m + 1 := by
        rw [← nat_add_one_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hnext]
      by_cases h0 : t % m = 0
      · rw [h0]
        simp only [cyc, ↓reduceIte, Nat.zero_add, one_ne_zero, Nat.sub_self, hf0]
        exact hvw
      · simp only [cyc, h0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        have heq : t % m - 1 + 1 = t % m := by omega
        rw [← heq]; exact hfE (t % m - 1) (by omega)
  have hdom : IsDominantPrio G π pmax :=
    ⟨fun T => ⟨(T + 1) * m, by nlinarith,
        by simp only [π, Nat.mul_mod_left, cyc, ↓reduceIte, hpv]⟩,
     0, fun t _ => hmax (π t) (hπS t)⟩
  exact (evenWinsPlay_iff_not_oddWinsPlay G π).mp (heven_paths π hπS hπE) ⟨pmax, hodd, hdom⟩

private theorem graph_pm_even_step {G : ParityGame n d} {E : Fin n → Fin n → Bool}
    {S : Finset (Fin n)} {pmax : Fin d} (hmax : ∀ v ∈ S, G.prio v ≤ pmax) (hev_max : Even pmax.val)
    {μ' : Fin n → OddTuple G}
    (hμ'_edge : ∀ v ∈ S \ S.filter (fun v => G.prio v = pmax),
      ∀ w ∈ S \ S.filter (fun v => G.prio v = pmax), E v w = true →
      EdgeProgress G (G.prio v) (μ' w : ProgVal G) (μ' v : ProgVal G))
    (hμ'_bot : ∀ v ∈ S \ S.filter (fun v => G.prio v = pmax),
      EdgeProgress G (G.prio v) (⊥ : ProgVal G) (μ' v : ProgVal G))
    (hμ'_supp : ∀ v ∈ S \ S.filter (fun v => G.prio v = pmax), ∀ j : Fin (d / 2),
      (∀ u ∈ S \ S.filter (fun v => G.prio v = pmax), G.prio u < oddPrio d j) →
      (μ' v).coord j = ⟨0, Nat.succ_pos _⟩) :
    ∃ μ : Fin n → OddTuple G,
      (∀ v ∈ S, ∀ w ∈ S, E v w = true →
        EdgeProgress G (G.prio v) (μ w : ProgVal G) (μ v : ProgVal G)) ∧
      (∀ v ∈ S, EdgeProgress G (G.prio v) (⊥ : ProgVal G) (μ v : ProgVal G)) ∧
      (∀ v ∈ S, ∀ j : Fin (d / 2), (∀ u ∈ S, G.prio u < oddPrio d j) →
        (μ v).coord j = ⟨0, Nat.succ_pos _⟩) := by
  let U : Finset (Fin n) := S.filter fun v => G.prio v = pmax
  let S' := S \ U
  let μ : Fin n → OddTuple G := fun v => if v ∈ U then ⊥ else μ' v
  have hμ_supp : ∀ v ∈ S, ∀ j : Fin (d / 2), (∀ u ∈ S, G.prio u < oddPrio d j) →
      (μ v).coord j = ⟨0, Nat.succ_pos _⟩ := fun v hvS j hj => by
    simp only [μ]; split_ifs with hvU
    · rfl
    · exact hμ'_supp v (Finset.mem_sdiff.mpr ⟨hvS, hvU⟩) j
        (fun u hu => hj u (Finset.mem_sdiff.mp hu).1)
  refine ⟨μ, fun v hvS w hwS hvw => ?_, fun v hvS => ?_, hμ_supp⟩
  · by_cases hvU : v ∈ U
    · have hpv : G.prio v = pmax := (Finset.mem_filter.mp hvU).2
      simp only [EdgeProgress, hpv, hev_max, ↓reduceIte, TruncLe, ProgVal.trunc, WithTop.coe_le_coe]
      have htrunc_zero : (μ w).trunc G pmax = ⊥ := OddTuple.ext fun j => by
        by_cases hj : j.val < truncLen d pmax
        · rw [OddTuple.trunc_coord_lt hj]
          have hgt : pmax < oddPrio d j := lt_of_le_of_ne ((oddPrio_ge_iff d pmax j).mpr hj)
            fun heq => Nat.not_even_iff_odd.mpr (heq ▸ oddPrio_odd d j) hev_max
          exact hμ_supp w hwS j (fun u hu => lt_of_le_of_lt (hmax u hu) hgt)
        · exact OddTuple.trunc_coord_ge (le_of_not_gt hj)
      rw [htrunc_zero]; exact bot_le
    · have hv' : v ∈ S' := Finset.mem_sdiff.mpr ⟨hvS, hvU⟩
      by_cases hwU : w ∈ U
      · simpa only [μ, hwU, hvU, ↓reduceIte, WithTop.coe_bot] using hμ'_bot v hv'
      · simpa only [μ, hvU, hwU, ↓reduceIte] using
          hμ'_edge v hv' w (Finset.mem_sdiff.mpr ⟨hwS, hwU⟩) hvw
  · by_cases hvU : v ∈ U
    · simp only [EdgeProgress, (Finset.mem_filter.mp hvU).2, hev_max, ↓reduceIte, TruncLe,
        ProgVal.trunc, μ, hvU, le_refl]
    · simpa only [μ, hvU, ↓reduceIte] using hμ'_bot v (Finset.mem_sdiff.mpr ⟨hvS, hvU⟩)

private theorem graph_pm_lift_trunc {G : ParityGame n d} {jmax : Fin (d / 2)} {p : Fin d}
    {a b a' b' : OddTuple G}
    (hlt0 : ∀ j : Fin (d / 2), j < jmax → a.coord j = ⟨0, Nat.succ_pos _⟩ ∧
      b.coord j = ⟨0, Nat.succ_pos _⟩ ∧ a'.coord j = ⟨0, Nat.succ_pos _⟩ ∧
      b'.coord j = ⟨0, Nat.succ_pos _⟩)
    (hjeq : a.coord jmax = b.coord jmax)
    (ha'0 : a'.coord jmax = ⟨0, Nat.succ_pos _⟩) (hb'0 : b'.coord jmax = ⟨0, Nat.succ_pos _⟩)
    (hgt : ∀ j : Fin (d / 2), jmax < j → a.coord j = a'.coord j ∧ b.coord j = b'.coord j)
    (hprog : EdgeProgress G p (a' : ProgVal G) (b' : ProgVal G)) :
    EdgeProgress G p (a : ProgVal G) (b : ProgVal G) := by
  have hlt_tr : a'.trunc G p < b'.trunc G p → a.trunc G p < b.trunc G p := by
    rintro ⟨j, hpre, hj⟩
    have hj_cut : j.val < truncLen d p := by
      by_contra hnot
      rw [OddTuple.trunc_coord_ge (le_of_not_gt hnot),
        OddTuple.trunc_coord_ge (le_of_not_gt hnot)] at hj
      exact _root_.lt_irrefl _ hj
    have hj_gt : jmax < j := by
      rcases lt_trichotomy j jmax with h1 | rfl | h3
      · rw [OddTuple.trunc_coord_lt hj_cut, OddTuple.trunc_coord_lt hj_cut,
          (hlt0 j h1).2.2.1, (hlt0 j h1).2.2.2] at hj
        exact absurd hj (_root_.lt_irrefl _)
      · rw [OddTuple.trunc_coord_lt hj_cut, OddTuple.trunc_coord_lt hj_cut, ha'0, hb'0] at hj
        exact absurd hj (_root_.lt_irrefl _)
      · exact h3
    refine ⟨j, fun r hr => ?_, ?_⟩
    · have hr_cut : r.val < truncLen d p := Nat.lt_trans hr hj_cut
      rw [OddTuple.trunc_coord_lt hr_cut, OddTuple.trunc_coord_lt hr_cut]
      rcases lt_trichotomy r jmax with h1 | rfl | h3
      · rw [(hlt0 r h1).1, (hlt0 r h1).2.1]
      · exact hjeq
      · have hpr := hpre r hr
        rw [OddTuple.trunc_coord_lt hr_cut, OddTuple.trunc_coord_lt hr_cut] at hpr
        rw [(hgt r h3).1, (hgt r h3).2, hpr]
    · rw [OddTuple.trunc_coord_lt hj_cut, OddTuple.trunc_coord_lt hj_cut] at hj ⊢
      rw [(hgt j hj_gt).1, (hgt j hj_gt).2]; exact hj
  have heq_tr : a'.trunc G p = b'.trunc G p → a.trunc G p = b.trunc G p := fun heq =>
    OddTuple.ext fun j => by
      by_cases hj : j.val < truncLen d p
      · rw [OddTuple.trunc_coord_lt hj, OddTuple.trunc_coord_lt hj]
        rcases lt_trichotomy j jmax with h1 | rfl | h3
        · rw [(hlt0 j h1).1, (hlt0 j h1).2.1]
        · exact hjeq
        · have hje := congrArg (fun t => t.coord j) heq
          rw [OddTuple.trunc_coord_lt hj, OddTuple.trunc_coord_lt hj] at hje
          rw [(hgt j h3).1, (hgt j h3).2, hje]
      · rw [OddTuple.trunc_coord_ge (le_of_not_gt hj), OddTuple.trunc_coord_ge (le_of_not_gt hj)]
  unfold EdgeProgress TruncLe TruncLtTop at hprog ⊢
  split_ifs at hprog ⊢
  · simp only [ProgVal.trunc, WithTop.coe_le_coe] at hprog ⊢
    rcases hprog with hlt | heq
    · exact Or.inl (hlt_tr hlt)
    · exact Or.inr (heq_tr heq)
  · rcases hprog with htop | hlt
    · exact absurd htop WithTop.coe_ne_top
    · exact Or.inr (WithTop.coe_lt_coe.mpr (hlt_tr (WithTop.coe_lt_coe.mp hlt)))

private theorem graph_pm_edge_of_jmax_lt {G : ParityGame n d} {jmax : Fin (d / 2)}
    {pmax p : Fin d} (hjmax_prio : oddPrio d jmax = pmax) (hp : p ≤ pmax) {a b : OddTuple G}
    (hlt0 : ∀ j : Fin (d / 2), j < jmax →
      a.coord j = ⟨0, Nat.succ_pos _⟩ ∧ b.coord j = ⟨0, Nat.succ_pos _⟩)
    (hltj : a.coord jmax < b.coord jmax) :
    EdgeProgress G p (a : ProgVal G) (b : ProgVal G) := by
  have hj_cut : jmax.val < truncLen d p := by rw [← oddPrio_ge_iff, hjmax_prio]; exact hp
  have hlt_t : a.trunc G p < b.trunc G p := ⟨jmax, fun r hr => by
    rw [OddTuple.trunc_coord_lt (Nat.lt_trans hr hj_cut),
      OddTuple.trunc_coord_lt (Nat.lt_trans hr hj_cut), (hlt0 r hr).1, (hlt0 r hr).2],
    by rw [OddTuple.trunc_coord_lt hj_cut, OddTuple.trunc_coord_lt hj_cut]; exact hltj⟩
  unfold EdgeProgress TruncLe TruncLtTop; split_ifs
  · exact WithTop.coe_le_coe.mpr (le_of_lt hlt_t)
  · exact Or.inr (WithTop.coe_lt_coe.mpr hlt_t)

open scoped Classical in
private theorem graph_pm_odd_step {G : ParityGame n d} {E : Fin n → Fin n → Bool}
    {S : Finset (Fin n)} {vmax : Fin n} (hvmaxS : vmax ∈ S)
    (hmax : ∀ v ∈ S, G.prio v ≤ G.prio vmax) (hodd_max : Odd (G.prio vmax).val)
    (heven : ∀ π : ℕ → Fin n, (∀ t, π t ∈ S) → (∀ t, E (π t) (π (t + 1)) = true) →
      EvenWinsPlay G π)
    {cnt : Fin n → ℕ}
    (hcnt_eq : cnt = fun v =>
      ((S.filter fun x => G.prio x = G.prio vmax).filter fun u => ReachIn S E v u).card)
    {μc : ℕ → Fin n → OddTuple G}
    (hμc_edge : ∀ c, ∀ v ∈ (S \ S.filter fun x => G.prio x = G.prio vmax).filter (cnt · = c),
      ∀ w ∈ (S \ S.filter fun x => G.prio x = G.prio vmax).filter (cnt · = c),
      E v w = true → EdgeProgress G (G.prio v) (μc c w : ProgVal G) (μc c v : ProgVal G))
    (hμc_bot : ∀ c, ∀ v ∈ (S \ S.filter fun x => G.prio x = G.prio vmax).filter (cnt · = c),
      EdgeProgress G (G.prio v) (⊥ : ProgVal G) (μc c v : ProgVal G))
    (hμc_supp : ∀ c, ∀ v ∈ (S \ S.filter fun x => G.prio x = G.prio vmax).filter (cnt · = c),
      ∀ j : Fin (d / 2),
      (∀ u ∈ (S \ S.filter fun x => G.prio x = G.prio vmax).filter (cnt · = c),
        G.prio u < oddPrio d j) →
      (μc c v).coord j = ⟨0, Nat.succ_pos _⟩) :
    ∃ μ : Fin n → OddTuple G,
      (∀ v ∈ S, ∀ w ∈ S, E v w = true →
        EdgeProgress G (G.prio v) (μ w : ProgVal G) (μ v : ProgVal G)) ∧
      (∀ v ∈ S, EdgeProgress G (G.prio v) (⊥ : ProgVal G) (μ v : ProgVal G)) ∧
      (∀ v ∈ S, ∀ j : Fin (d / 2), (∀ u ∈ S, G.prio u < oddPrio d j) →
        (μ v).coord j = ⟨0, Nat.succ_pos _⟩) := by
  let pmax := G.prio vmax
  let U : Finset (Fin n) := S.filter fun v => G.prio v = pmax
  let S' := S \ U
  let jmax : Fin (d / 2) := oddIdx d pmax hodd_max
  have hjmax_prio : oddPrio d jmax = pmax := oddPrio_oddIdx d pmax hodd_max
  have hcnt_le : ∀ v : Fin n, cnt v ≤ G.oddCount jmax := fun v => by
    rw [hcnt_eq]
    exact le_trans (Finset.card_filter_le U _) (Finset.card_le_card fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.trans hjmax_prio.symm⟩)
  have hcnt_pos : ∀ v ∈ U, 1 ≤ cnt v := fun v hvU => by
    rw [hcnt_eq]
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
      ⟨hvU, ReachIn.refl (Finset.filter_subset _ S hvU)⟩⟩
  have hcnt_edge : ∀ v ∈ S, ∀ w ∈ S, E v w = true → cnt w ≤ cnt v ∧ (v ∈ U → cnt w < cnt v) := by
    intro v hvS w hwS hvw
    rw [hcnt_eq]
    have hsub : U.filter (fun u => ReachIn S E w u) ⊆ U.filter (fun u => ReachIn S E v u) :=
      fun u hu => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hu).1, ReachIn.step hvS hwS hvw (Finset.mem_filter.mp hu).2⟩
    refine ⟨Finset.card_le_card hsub, fun hvU => Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset hsub).mpr
        ⟨v, Finset.mem_filter.mpr ⟨hvU, ReachIn.refl hvS⟩, fun hmem =>
          no_self_cycle_in_S hmax hodd_max heven hvS (Finset.mem_filter.mp hvU).2 hvw
            (Finset.mem_filter.mp hmem).2⟩)⟩
  let μ : Fin n → OddTuple G := fun v =>
    { coord := fun j =>
        if j < jmax then ⟨0, Nat.succ_pos _⟩
        else if hjeq : j = jmax then hjeq ▸ ⟨cnt v, Nat.lt_succ_of_le (hcnt_le v)⟩
        else if v ∈ U then ⟨0, Nat.succ_pos _⟩
        else (μc (cnt v) v).coord j }
  have hμ_lt : ∀ v j, j < jmax → (μ v).coord j = ⟨0, Nat.succ_pos _⟩ :=
    fun v j hj => by simp only [μ, hj, ↓reduceIte]
  have hμ_at : ∀ v, ((μ v).coord jmax).val = cnt v :=
    fun v => by simp only [μ, _root_.lt_irrefl jmax, ↓reduceIte, ↓reduceDIte]
  have hμ_gt_U : ∀ v ∈ U, ∀ j, jmax < j → (μ v).coord j = ⟨0, Nat.succ_pos _⟩ :=
    fun v hvU j hj => by simp only [μ, not_lt_of_gt hj, ne_of_gt hj, hvU, ↓reduceIte, ↓reduceDIte]
  have hμ_gt_nU : ∀ v, v ∉ U → ∀ j, jmax < j → (μ v).coord j = (μc (cnt v) v).coord j :=
    fun v hvNU j hj => by simp only [μ, not_lt_of_gt hj, ne_of_gt hj, hvNU, ↓reduceIte, ↓reduceDIte]
  have hμc_zero : ∀ v ∈ S', ∀ j : Fin (d / 2), j ≤ jmax →
      (μc (cnt v) v).coord j = ⟨0, Nat.succ_pos _⟩ := by
    intro v hv' j hj
    refine hμc_supp (cnt v) v (Finset.mem_filter.mpr ⟨hv', rfl⟩) j fun u hu => ?_
    have hu' := (Finset.mem_filter.mp hu).1; have huS := (Finset.mem_sdiff.mp hu').1
    have hu_lt : G.prio u < pmax := lt_of_le_of_ne (hmax u huS)
      fun heq => (Finset.mem_sdiff.mp hu').2 (Finset.mem_filter.mpr ⟨huS, heq⟩)
    have hp_le : pmax ≤ oddPrio d j := hjmax_prio ▸ (lt_or_eq_of_le hj).elim
      (fun hlt => le_of_lt ((oddPrio_strictAnti d).mp hlt)) (fun h => h ▸ le_rfl)
    exact lt_of_lt_of_le hu_lt hp_le
  refine ⟨μ, fun v hvS w hwS hvw => ?_, fun v hvS => ?_, fun v _ j hj =>
    hμ_lt v j ((oddPrio_strictAnti d).mpr (hjmax_prio.symm ▸ hj vmax hvmaxS))⟩
  · obtain ⟨hcnt_le_vw, hcnt_lt_U⟩ := hcnt_edge v hvS w hwS hvw
    by_cases hlt_cnt : cnt w < cnt v
    · exact graph_pm_edge_of_jmax_lt hjmax_prio (hmax v hvS)
        (fun j hj => ⟨hμ_lt w j hj, hμ_lt v j hj⟩)
        (by simp only [Fin.lt_def, hμ_at]; exact hlt_cnt)
    · have hcnt_eq' : cnt w = cnt v := by omega
      have hvNU : v ∉ U := fun hvU => hlt_cnt (hcnt_lt_U hvU)
      have hv' : v ∈ S' := Finset.mem_sdiff.mpr ⟨hvS, hvNU⟩
      have hjeq : (μ w).coord jmax = (μ v).coord jmax := Fin.ext (by simp only [hμ_at, hcnt_eq'])
      by_cases hwU : w ∈ U
      · exact graph_pm_lift_trunc (a' := ⊥) (b' := μc (cnt v) v)
          (fun j hj => ⟨hμ_lt w j hj, hμ_lt v j hj, rfl, hμc_zero v hv' j (le_of_lt hj)⟩)
          hjeq rfl (hμc_zero v hv' jmax le_rfl)
          (fun j hj => ⟨hμ_gt_U w hwU j hj, hμ_gt_nU v hvNU j hj⟩)
          (hμc_bot (cnt v) v (Finset.mem_filter.mpr ⟨hv', rfl⟩))
      · have hw' : w ∈ S' := Finset.mem_sdiff.mpr ⟨hwS, hwU⟩
        exact graph_pm_lift_trunc (a' := μc (cnt v) w) (b' := μc (cnt v) v)
          (fun j hj => ⟨hμ_lt w j hj, hμ_lt v j hj,
            hcnt_eq' ▸ hμc_zero w hw' j (le_of_lt hj), hμc_zero v hv' j (le_of_lt hj)⟩)
          hjeq (hcnt_eq' ▸ hμc_zero w hw' jmax le_rfl) (hμc_zero v hv' jmax le_rfl)
          (fun j hj => ⟨by rw [hμ_gt_nU w hwU j hj, hcnt_eq'], hμ_gt_nU v hvNU j hj⟩)
          (hμc_edge (cnt v) v (Finset.mem_filter.mpr ⟨hv', rfl⟩) w
            (Finset.mem_filter.mpr ⟨hw', hcnt_eq'⟩) hvw)
  · by_cases hcnt0 : 0 < cnt v
    · exact graph_pm_edge_of_jmax_lt hjmax_prio (hmax v hvS) (fun j hj => ⟨rfl, hμ_lt v j hj⟩)
        (by simp only [Fin.lt_def, hμ_at]; exact hcnt0)
    · have hv0 : cnt v = 0 := by omega
      have hvNU : v ∉ U := fun hvU => by have := hcnt_pos v hvU; omega
      have hv' : v ∈ S' := Finset.mem_sdiff.mpr ⟨hvS, hvNU⟩
      exact graph_pm_lift_trunc (a' := ⊥) (b' := μc (cnt v) v)
        (fun j hj => ⟨rfl, hμ_lt v j hj, rfl, hμc_zero v hv' j (le_of_lt hj)⟩)
        (Fin.ext (by simp only [hμ_at, hv0]; rfl)) rfl (hμc_zero v hv' jmax le_rfl)
        (fun j hj => ⟨rfl, hμ_gt_nU v hvNU j hj⟩)
        (hμc_bot (cnt v) v (Finset.mem_filter.mpr ⟨hv', rfl⟩))

private theorem graph_progress_measure_exists (G : ParityGame n d) (E : Fin n → Fin n → Bool) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card ≤ m →
      (∀ π : ℕ → Fin n, (∀ t, π t ∈ S) → (∀ t, E (π t) (π (t + 1)) = true) → EvenWinsPlay G π) →
      ∃ μ : Fin n → OddTuple G,
        (∀ v ∈ S, ∀ w ∈ S, E v w = true →
          EdgeProgress G (G.prio v) (μ w : ProgVal G) (μ v : ProgVal G)) ∧
        (∀ v ∈ S, EdgeProgress G (G.prio v) (⊥ : ProgVal G) (μ v : ProgVal G)) ∧
        (∀ v ∈ S, ∀ j : Fin (d / 2), (∀ u ∈ S, G.prio u < oddPrio d j) →
          (μ v).coord j = ⟨0, Nat.succ_pos _⟩) := by
  classical
  have emptyGraph : ∃ μ : Fin n → OddTuple G,
      (∀ v ∈ (∅ : Finset (Fin n)), ∀ w ∈ (∅ : Finset (Fin n)), E v w = true →
        EdgeProgress G (G.prio v) (μ w : ProgVal G) (μ v : ProgVal G)) ∧
      (∀ v ∈ (∅ : Finset (Fin n)), EdgeProgress G (G.prio v) (⊥ : ProgVal G) (μ v : ProgVal G)) ∧
      (∀ v ∈ (∅ : Finset (Fin n)), ∀ j : Fin (d / 2),
        (∀ u ∈ (∅ : Finset (Fin n)), G.prio u < oddPrio d j) →
        (μ v).coord j = ⟨0, Nat.succ_pos _⟩) :=
    ⟨fun _ => ⊥, fun _ hv => absurd hv (notMem_empty _),
      fun _ hv => absurd hv (notMem_empty _), fun _ hv => absurd hv (notMem_empty _)⟩
  intro m
  induction m with
  | zero =>
    intro S hcard _
    exact (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)) ▸ emptyGraph
  | succ m ih =>
    intro S hcard heven
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact emptyGraph
    · obtain ⟨vmax, hvmaxS, hmax, hUne⟩ := exists_max_prio_slice G hSne
      let U : Finset (Fin n) := S.filter fun v => G.prio v = G.prio vmax
      let S' := S \ U
      have hS'_card : S'.card ≤ m := Nat.le_of_lt_succ
        (lt_of_lt_of_le (card_sdiff_lt_of_nonempty (Finset.filter_subset _ S) hUne) hcard)
      by_cases hev_max : Even (G.prio vmax).val
      · obtain ⟨μ', hμ'_edge, hμ'_bot, hμ'_supp⟩ := ih S' hS'_card
          (fun π hπS hπE => heven π (fun t => (Finset.mem_sdiff.mp (hπS t)).1) hπE)
        exact graph_pm_even_step hmax hev_max hμ'_edge hμ'_bot hμ'_supp
      · let cnt : Fin n → ℕ := fun v => (U.filter fun u => ReachIn S E v u).card
        have hrec : ∀ c : ℕ, ∃ μc : Fin n → OddTuple G,
            (∀ v ∈ S'.filter (fun x => cnt x = c), ∀ w ∈ S'.filter (fun x => cnt x = c),
              E v w = true → EdgeProgress G (G.prio v) (μc w : ProgVal G) (μc v : ProgVal G)) ∧
            (∀ v ∈ S'.filter (fun x => cnt x = c),
              EdgeProgress G (G.prio v) (⊥ : ProgVal G) (μc v : ProgVal G)) ∧
            (∀ v ∈ S'.filter (fun x => cnt x = c), ∀ j : Fin (d / 2),
              (∀ u ∈ S'.filter (fun x => cnt x = c), G.prio u < oddPrio d j) →
              (μc v).coord j = ⟨0, Nat.succ_pos _⟩) := fun c =>
          ih (S'.filter fun x => cnt x = c) (le_trans (Finset.card_filter_le S' _) hS'_card)
            (fun π hπS hπE => heven π
              (fun t => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hπS t)).1).1) hπE)
        choose μc hμc_edge hμc_bot hμc_supp using hrec
        exact graph_pm_odd_step hvmaxS hmax (Nat.not_even_iff_odd.mp hev_max) heven rfl
          hμc_edge hμc_bot hμc_supp

/-! #### Completeness, Exact Winning Regions, and Positional Determinacy -/

/-- Completeness of Jurdziński's least progress measure: on `{v | leastProgressMeasure G v = ⊤}`,
Odd has a positional winning strategy. -/
theorem completeness_oddStrategy (G : ParityGame n d) :
    ∃ σO : Fin n → Fin n,
      IsWinningStrategyOddOn G σO {v : Fin n | leastProgressMeasure G v = ⊤} := by
  classical
  have hsub_univ : IsSubgame G Finset.univ := fun v _ => by
    obtain ⟨w, hw⟩ := G.total v; exact ⟨w, Finset.mem_univ w, hw⟩
  obtain ⟨WE, σE, σO, _, hE_win, hO_win⟩ := subgame_positional_determinacy G n Finset.univ
    (by simp only [Finset.card_univ, Fintype.card_fin, le_refl]) hsub_univ
  let Eσ : Fin n → Fin n → Bool := fun v w =>
    match G.owner v with | .even => decide (w = σE v) | .odd => G.edge v w
  have hWE_closed : ∀ v ∈ WE, ∀ w : Fin n, Eσ v w = true → w ∈ WE ∧ G.edge v w = true := by
    intro v hv w hvw
    have hedge : G.edge v w = true := by
      simp only [Eσ] at hvw
      cases hown : G.owner v
      · rw [hown] at hvw
        rw [decide_eq_true_eq.mp hvw]
        exact (hE_win.1 v (Finset.mem_univ v) hown).2
      · rwa [hown] at hvw
    have hconf : G.owner v = .even → w = σE v := fun hown => by
      simp only [Eσ, hown] at hvw; exact decide_eq_true_eq.mp hvw
    exact ⟨winningSubStrategy_closed (Finset.subset_univ WE) hE_win hO_win v hv w
      (Finset.mem_univ w) hedge hconf, hedge⟩
  have hWE_even : ∀ π : ℕ → Fin n, (∀ t, π t ∈ WE) → (∀ t, Eσ (π t) (π (t + 1)) = true) →
      EvenWinsPlay G π := fun π hπW hπE =>
    hE_win.2 (π 0) (hπW 0) π
      ⟨fun _ => Finset.mem_univ _, fun t => (hWE_closed (π t) (hπW t) (π (t + 1)) (hπE t)).2⟩
      rfl (fun t hown => by
        have he := hπE t; simp only [Eσ, hown] at he; exact decide_eq_true_eq.mp he)
  obtain ⟨μ, hμ_edge, _, _⟩ := graph_progress_measure_exists G Eσ WE.card WE le_rfl hWE_even
  let ρ : Fin n → ProgVal G := fun v => if v ∈ WE then (μ v : ProgVal G) else ⊤
  have hρ_pm : IsParityProgressMeasure G ρ := by
    intro v
    by_cases hvW : v ∈ WE
    · cases hown : G.owner v
      · have hEedge : Eσ v (σE v) = true := by simp only [Eσ, hown, decide_true]
        obtain ⟨hwW, hvw⟩ := hWE_closed v hvW (σE v) hEedge
        refine ⟨σE v, hvw, ?_⟩
        simpa only [ρ, hvW, hwW, ↓reduceIte] using hμ_edge v hvW (σE v) hwW hEedge
      · intro w hvw
        have hEedge : Eσ v w = true := by simp only [Eσ, hown, hvw]
        have hwW := (hWE_closed v hvW w hEedge).1
        simpa only [ρ, hvW, hwW, ↓reduceIte] using hμ_edge v hvW w hwW hEedge
    · cases G.owner v
      · obtain ⟨w, hvw⟩ := G.total v
        exact ⟨w, hvw, by simp only [ρ, hvW, ↓reduceIte]; exact edgeProgress_top G (G.prio v) _⟩
      · intro w _; simp only [ρ, hvW, ↓reduceIte]; exact edgeProgress_top G (G.prio v) _
  have hle : leastProgressMeasure G ≤ ρ := leastProgressMeasure_le hρ_pm
  refine ⟨σO, fun v hown => (hO_win.1 v (Finset.mem_univ v) hown).2,
    fun v₀ hv₀ π hvalid hπ0 hconf => ?_⟩
  have hv0_not_WE : v₀ ∉ WE := fun hvW => by
    have h1 := hle v₀; rw [hv₀] at h1
    simp only [ρ, hvW, ↓reduceIte, top_le_iff] at h1
    exact WithTop.coe_ne_top h1
  exact hO_win.2 v₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hv0_not_WE⟩)
    π ⟨fun _ => Finset.mem_univ _, hvalid⟩ hπ0 hconf

/-- Exact characterization of Even's winning region: Even wins from `v` iff
`leastProgressMeasure G v ≠ ⊤`. -/
theorem evenWinsFrom_iff_leastProgressMeasure_ne_top (G : ParityGame n d) (v : Fin n) :
    EvenWinsFrom G v ↔ leastProgressMeasure G v ≠ ⊤ := by
  constructor
  · intro hEv heq
    obtain ⟨σO, hO⟩ := completeness_oddStrategy G
    refine not_evenWinsFrom_and_oddWinsFrom G v ⟨hEv, ⟨σO, hO.1, fun u hu => ?_⟩⟩
    exact hO.2 u (by rw [Set.mem_singleton_iff.mp hu]; exact heq)
  · intro hne
    have hsound := soundness_evenStrategy (leastProgressMeasure_isProgressMeasure G)
    refine ⟨evenStrategy G (leastProgressMeasure G), hsound.1, fun u hu => ?_⟩
    exact hsound.2 u (by rw [Set.mem_singleton_iff.mp hu]; exact hne)

/-- Exact characterization of Odd's winning region: Odd wins from `v` iff
`leastProgressMeasure G v = ⊤`. -/
theorem oddWinsFrom_iff_leastProgressMeasure_eq_top (G : ParityGame n d) (v : Fin n) :
    OddWinsFrom G v ↔ leastProgressMeasure G v = ⊤ := by
  constructor
  · intro hOdd; by_contra hne
    exact not_evenWinsFrom_and_oddWinsFrom G v
      ⟨(evenWinsFrom_iff_leastProgressMeasure_ne_top G v).mpr hne, hOdd⟩
  · intro heq
    obtain ⟨σO, hO⟩ := completeness_oddStrategy G
    refine ⟨σO, hO.1, fun u hu => ?_⟩
    exact hO.2 u (by rw [Set.mem_singleton_iff.mp hu]; exact heq)

/-- Uniform positional determinacy of finite total parity games, refining the internal Zielonka
attractor-induction positional-determinacy proof (via `completeness_oddStrategy`) with the
computable `leastProgressMeasure` winning-region partition and `evenStrategy` extraction. -/
theorem positional_determinacy (G : ParityGame n d) :
    ∃ σO : Fin n → Fin n,
      IsWinningStrategyEvenOn G (evenStrategy G (leastProgressMeasure G))
        {v : Fin n | leastProgressMeasure G v ≠ ⊤} ∧
      IsWinningStrategyOddOn G σO {v : Fin n | leastProgressMeasure G v = ⊤} := by
  obtain ⟨σO, hO⟩ := completeness_oddStrategy G
  exact ⟨σO, soundness_evenStrategy (leastProgressMeasure_isProgressMeasure G), hO⟩

/-! ### 5. Combinatorial Lift-Trace Edge Counts & Specializations -/

/-- A list `vs` of vertices is a valid strict single-vertex lifting trace from `ρ₀` if each step
strictly increases the lifted vertex's measure. -/
@[expose] def StrictLiftTrace (G : ParityGame n d) : List (Fin n) → (Fin n → ProgVal G) → Prop
  | [], _ => True
  | v :: vs, ρ => ρ v < lift G ρ v ∧ StrictLiftTrace G vs (liftAt G ρ v)

/-- Result of applying a sequence of single-vertex lifts `liftAt G` starting from `ρ₀`. -/
@[expose] def applyLifts (G : ParityGame n d) (vs : List (Fin n)) (ρ₀ : Fin n → ProgVal G) :
    Fin n → ProgVal G :=
  vs.foldl (liftAt G) ρ₀

/-- Combinatorial sum of outgoing degrees `G.outdeg v` along a lifting trace `vs`. Counts
edge-progress evaluations for strictly successful lifts only; does not charge `⌊d / 2⌋`-coordinate
tuple comparisons, liftable-vertex search, or `List.finRange n` scans in `lift`. -/
@[expose] def strictLiftEdgeWork (G : ParityGame n d) (vs : List (Fin n)) : ℕ :=
  (vs.map G.outdeg).sum

/-- Combinatorial sum of incoming degrees `G.indeg v` (predecessor-notification triggers) along a
lifting trace `vs`. Omits the initial `|E|` worklist seeding pass and does not charge
`⌊d / 2⌋`-coordinate tuple comparisons or liftable-vertex scheduling. -/
@[expose] def inEdgeTriggerWork (G : ParityGame n d) (vs : List (Fin n)) : ℕ :=
  (vs.map G.indeg).sum

private theorem applyLifts_le_of_pm {G : ParityGame n d} {ρ₀ ρ : Fin n → ProgVal G}
    (hpm : IsParityProgressMeasure G ρ) (h0 : ρ₀ ≤ ρ) (vs : List (Fin n)) :
    applyLifts G vs ρ₀ ≤ ρ := by
  induction vs generalizing ρ₀ with
  | nil => exact h0
  | cons v vs ih =>
    refine ih (fun u => ?_)
    dsimp only [liftAt]
    by_cases huv : u = v
    · subst huv
      simp only [Function.update_self]
      exact max_le (h0 u) (le_trans (lift_mono G u h0)
        ((isParityProgressMeasure_iff_lift_le G ρ).mp hpm u))
    · simp only [Function.update_of_ne huv]; exact h0 u

private theorem strictLiftTrace_count_rank {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) (u : Fin n) :
    (ρ₀ u).rank + vs.count u ≤ (applyLifts G vs ρ₀ u).rank := by
  induction vs generalizing ρ₀ with
  | nil => simp only [List.count_nil, add_zero, applyLifts, List.foldl_nil, le_refl]
  | cons v vs ih =>
    obtain ⟨hlt, htail⟩ := h
    have hih := ih htail
    simp only [applyLifts, List.foldl_cons] at hih ⊢
    by_cases huv : u = v
    · subst huv
      have hupd : liftAt G ρ₀ u u = lift G ρ₀ u := by
        simp only [liftAt, Function.update_self, max_eq_right (le_of_lt hlt)]
      have hrank_lt : (ρ₀ u).rank < (liftAt G ρ₀ u u).rank := by
        rw [hupd]; exact ProgVal.rank_lt_iff.mpr hlt
      rw [List.count_cons_self]; omega
    · have hcnt : (v :: vs).count u = vs.count u := List.count_cons_of_ne (Ne.symm huv)
      have hupd : liftAt G ρ₀ v u = ρ₀ u := by simp only [liftAt, Function.update_of_ne huv]
      rw [hupd] at hih; rw [hcnt]; exact hih

/-- Per-vertex strict lift bound: every vertex `u` is strictly lifted at most
`G.maxRank = ∏ j, (oddCount G j + 1)` times in any valid lifting trace. -/
theorem strictLiftTrace_count_le {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) (u : Fin n) :
    vs.count u ≤ G.maxRank := by
  have h1 := strictLiftTrace_count_rank h u
  have h2 := (applyLifts G vs ρ₀ u).rank_le_maxRank
  omega

private theorem list_map_sum_eq_finset_sum {f : Fin n → ℕ} (vs : List (Fin n)) :
    (vs.map f).sum = ∑ u : Fin n, vs.count u * f u := by
  induction vs with
  | nil => simp only [List.map_nil, List.sum_nil, List.count_nil, zero_mul, Finset.sum_const_zero]
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have h1 := Finset.add_sum_erase Finset.univ (fun u : Fin n => (v :: vs).count u * f u)
      (Finset.mem_univ v)
    have h2 := Finset.add_sum_erase Finset.univ (fun u : Fin n => vs.count u * f u)
      (Finset.mem_univ v)
    have hrest : ∑ u ∈ Finset.univ.erase v, (v :: vs).count u * f u =
        ∑ u ∈ Finset.univ.erase v, vs.count u * f u :=
      Finset.sum_congr rfl fun u hu => by
        rw [List.count_cons_of_ne (Ne.symm (Finset.mem_erase.mp hu).1)]
    rw [← h1, ← h2, hrest, List.count_cons_self]; ring

/-- Total strict lifts in any arbitrary-order lifting trace is bounded by
`n * ∏ j, (oddCount G j + 1)`. -/
theorem strictLiftTrace_length_le {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    vs.length ≤ G.maxTotalRank := by
  have hlen : vs.length = ∑ u : Fin n, vs.count u := by
    have h1 := list_map_sum_eq_finset_sum (f := fun _ : Fin n => 1) vs
    simpa only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] using h1
  rw [hlen]
  calc ∑ u : Fin n, vs.count u
      ≤ ∑ _u : Fin n, G.maxRank := Finset.sum_le_sum fun u _ => strictLiftTrace_count_le h u
    _ = G.maxTotalRank := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          ParityGame.maxTotalRank]

private theorem trace_weighted_sum_le {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) (w : Fin n → ℕ) :
    (vs.map w).sum ≤ (∑ u : Fin n, w u) * G.maxRank := by
  rw [list_map_sum_eq_finset_sum]
  calc ∑ u : Fin n, vs.count u * w u
      ≤ ∑ u : Fin n, G.maxRank * w u :=
        Finset.sum_le_sum fun u _ => Nat.mul_le_mul_right _ (strictLiftTrace_count_le h u)
    _ = (∑ u : Fin n, w u) * G.maxRank := by rw [← Finset.mul_sum, Nat.mul_comm]

/-- Combinatorial outgoing-degree sum bound along any strict lifting trace:
`strictLiftEdgeWork G vs ≤ |E| * ∏ j, (oddCount G j + 1)`. -/
theorem strictLiftEdgeWork_le {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    strictLiftEdgeWork G vs ≤ G.edgeCount * G.maxRank :=
  trace_weighted_sum_le h G.outdeg

/-- Combinatorial incoming predecessor-trigger sum bound along any strict lifting trace:
`inEdgeTriggerWork G vs ≤ |E| * ∏ j, (oddCount G j + 1)`. -/
theorem inEdgeTriggerWork_le {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    inEdgeTriggerWork G vs ≤ G.edgeCount * G.maxRank := by
  unfold inEdgeTriggerWork
  simpa only [G.sum_indeg_eq_edgeCount] using trace_weighted_sum_le h G.indeg

/-- Confluence of chaotic/arbitrary-order lifting: any lifting trace from `⊥` that terminates
at a locally stable measure produces the exact least parity progress measure. -/
theorem strictLiftTrace_eq_leastProgressMeasure {G : ParityGame n d} {vs : List (Fin n)}
    (hstable : ∀ v : Fin n,
      ¬ (applyLifts G vs (fun _ => ⊥) v < lift G (applyLifts G vs (fun _ => ⊥)) v)) :
    applyLifts G vs (fun _ => ⊥) = leastProgressMeasure G := by
  have hpm : IsParityProgressMeasure G (applyLifts G vs (fun _ => ⊥)) :=
    (isParityProgressMeasure_iff_lift_le G _).mpr fun v => le_of_not_gt (hstable v)
  exact le_antisymm
    (applyLifts_le_of_pm (leastProgressMeasure_isProgressMeasure G) (fun _ => bot_le) vs)
    (leastProgressMeasure_le hpm)

private theorem potential_lt_liftAt {G : ParityGame n d} {ρ : Fin n → ProgVal G} {v : Fin n}
    (hv : ρ v < lift G ρ v) : potential G ρ < potential G (liftAt G ρ v) :=
  potential_lt_of_lt (le_liftAt G ρ v) fun heq => by
    have h1 : liftAt G ρ v v = ρ v := congrFun heq.symm v
    simp only [liftAt, Function.update_self, max_eq_right (le_of_lt hv)] at h1
    exact _root_.lt_irrefl _ (h1 ▸ hv)

private theorem exists_strictLiftTrace_to_stable (G : ParityGame n d) :
    ∀ (k : ℕ) (ρ : Fin n → ProgVal G), G.maxTotalRank - potential G ρ ≤ k →
      ∃ vs : List (Fin n), StrictLiftTrace G vs ρ ∧
        ∀ v : Fin n, ¬ (applyLifts G vs ρ v < lift G (applyLifts G vs ρ) v) := by
  intro k
  induction k with
  | zero =>
    intro ρ hk
    refine ⟨[], trivial, fun v hv => ?_⟩
    simp only [applyLifts, List.foldl_nil] at hv
    have hlt := potential_lt_liftAt hv
    have hcap := potential_le_maxTotalRank G (liftAt G ρ v)
    omega
  | succ k ih =>
    intro ρ hk
    by_cases hstable : ∀ v : Fin n, ¬ (ρ v < lift G ρ v)
    · exact ⟨[], trivial, hstable⟩
    · push Not at hstable
      obtain ⟨v, hv⟩ := hstable
      have hlt := potential_lt_liftAt hv
      obtain ⟨vs, htrace, hfin⟩ := ih (liftAt G ρ v) (by omega)
      exact ⟨v :: vs, ⟨hv, htrace⟩, hfin⟩

/-- Existence of a terminating strict single-vertex lifting trace from `⊥` reaching
`leastProgressMeasure G`, linking asynchronous trace bounds (`strictLiftEdgeWork_le`,
`inEdgeTriggerWork_le`, `strictLiftTrace_length_le`) directly to solving `G`. -/
theorem exists_strictLiftTrace_eq_leastProgressMeasure (G : ParityGame n d) :
    ∃ vs : List (Fin n),
      StrictLiftTrace G vs (fun _ => ⊥) ∧
      applyLifts G vs (fun _ => ⊥) = leastProgressMeasure G := by
  obtain ⟨vs, htrace, hstable⟩ :=
    exists_strictLiftTrace_to_stable G G.maxTotalRank (fun _ => ⊥) (Nat.sub_le _ _)
  exact ⟨vs, htrace, strictLiftTrace_eq_leastProgressMeasure hstable⟩

/-- Combined AM-GM outgoing-degree trace bound:
`(d / 2)^(d / 2) * strictLiftEdgeWork G vs ≤ |E| * (n + d / 2)^(d / 2)`. -/
theorem strictLiftEdgeWork_am_gm_bound {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    (d / 2) ^ (d / 2) * strictLiftEdgeWork G vs ≤ G.edgeCount * (n + d / 2) ^ (d / 2) := by
  calc (d / 2) ^ (d / 2) * strictLiftEdgeWork G vs
      ≤ (d / 2) ^ (d / 2) * (G.edgeCount * G.maxRank) :=
        Nat.mul_le_mul_left _ (strictLiftEdgeWork_le h)
    _ = G.edgeCount * ((d / 2) ^ (d / 2) * G.maxRank) := by ring
    _ ≤ G.edgeCount * (n + d / 2) ^ (d / 2) := Nat.mul_le_mul_left _ (maxRank_am_gm_bound G)

/-- Combined truncation-free ceiling-power outgoing-degree trace bound for `1 ≤ d / 2`. -/
theorem strictLiftEdgeWork_ceil_bound {G : ParityGame n d} (hk : 1 ≤ d / 2) {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    strictLiftEdgeWork G vs ≤ G.edgeCount * ((n + d / 2 - 1) / (d / 2) + 1) ^ (d / 2) :=
  le_trans (strictLiftEdgeWork_le h) (Nat.mul_le_mul_left _ (maxRank_ceil_bound G hk))

/-- Fixed-priority combinatorial trace edge-count bound: for any priority bound `d`,
`strictLiftEdgeWork G vs ≤ |E| * (n + 1)^(d / 2)`. -/
theorem strictLiftEdgeWork_poly_fixed_d {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    strictLiftEdgeWork G vs ≤ G.edgeCount * (n + 1) ^ (d / 2) :=
  le_trans (strictLiftEdgeWork_le h) (Nat.mul_le_mul_left _ (maxRank_le_succ_pow G))

/-- Combinatorial synchronous-round edge-count product bound:
`G.maxTotalRank * |E| ≤ n * |E| * (n + 1)^(d / 2)`. -/
theorem syncLiftEdgeWork_le (G : ParityGame n d) :
    G.maxTotalRank * G.edgeCount ≤ n * G.edgeCount * (n + 1) ^ (d / 2) := by
  calc G.maxTotalRank * G.edgeCount
      = n * G.edgeCount * G.maxRank := by rw [ParityGame.maxTotalRank]; ring
    _ ≤ n * G.edgeCount * (n + 1) ^ (d / 2) := Nat.mul_le_mul_left _ (maxRank_le_succ_pow G)

/-- Specialization to `d ≤ 3` (`d / 2 ≤ 1`, including Büchi/co-Büchi games): `G.maxRank ≤ n + 1`. -/
theorem maxRank_le_of_d_le_three (G : ParityGame n d) (hd : d ≤ 3) :
    G.maxRank ≤ n + 1 := by
  have hk : d / 2 ≤ 1 := by omega
  calc G.maxRank
      ≤ (n + 1) ^ (d / 2) := maxRank_le_succ_pow G
    _ ≤ (n + 1) ^ 1 := Nat.pow_le_pow_right (Nat.succ_pos n) hk
    _ = n + 1 := pow_one (n + 1)

/-- Specialization to `d ≤ 3` (`d / 2 ≤ 1`, including Büchi/co-Büchi games):
`strictLiftEdgeWork G vs ≤ |E| * (n + 1)`. -/
theorem strictLiftEdgeWork_le_of_d_le_three {G : ParityGame n d} (hd : d ≤ 3) {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    strictLiftEdgeWork G vs ≤ G.edgeCount * (n + 1) :=
  le_trans (strictLiftEdgeWork_le h) (Nat.mul_le_mul_left _ (maxRank_le_of_d_le_three G hd))

/-- Specialization to `d ≤ 3` (`d / 2 ≤ 1`): synchronous-round upper bound `n * (n + 1)`. -/
theorem maxTotalRank_le_of_d_le_three (G : ParityGame n d) (hd : d ≤ 3) :
    G.maxTotalRank ≤ n * (n + 1) :=
  Nat.mul_le_mul_left n (maxRank_le_of_d_le_three G hd)

/-- For `d ≤ 1` (all priorities are `0`, even), the least progress measure is identically `⊥`. -/
theorem leastProgressMeasure_eq_bot_of_d_le_one (G : ParityGame n d) (hd : d ≤ 1) :
    leastProgressMeasure G = fun _ => ⊥ := by
  have hpm : IsParityProgressMeasure G (fun _ => ⊥) := fun v => by
    have h0 : (G.prio v).val = 0 := by have := (G.prio v).isLt; omega
    have hev : Even (G.prio v).val := h0 ▸ ⟨0, rfl⟩
    have hstep : EdgeProgress G (G.prio v) ⊥ ⊥ := by
      simp only [EdgeProgress, hev, ↓reduceIte, TruncLe, le_refl]
    cases G.owner v
    · obtain ⟨w, hvw⟩ := G.total v; exact ⟨w, hvw, hstep⟩
    · exact fun _ _ => hstep
  exact le_antisymm (leastProgressMeasure_le hpm) (fun _ => bot_le)

/-- For `d ≤ 3` (including Büchi/co-Büchi games), any vertex in Even's winning region undergoes
strictly fewer than `n` strict lifts (`≤ n - 1`) in any valid lifting trace from `⊥`. -/
theorem win_vertex_lift_lt_n_of_d_le_three {G : ParityGame n d} (hd : d ≤ 3) {vs : List (Fin n)}
    (h : StrictLiftTrace G vs (fun _ => ⊥)) {v : Fin n} (hwin : leastProgressMeasure G v ≠ ⊤) :
    vs.count v < n := by
  have hle_lpm :=
    applyLifts_le_of_pm (leastProgressMeasure_isProgressMeasure G) (fun _ => bot_le) vs
  have hcnt := strictLiftTrace_count_rank h v
  rw [ProgVal.rank_bot, zero_add] at hcnt
  have hfin_rank : (leastProgressMeasure G v).rank < G.maxRank := by
    cases hval : leastProgressMeasure G v with
    | none => exact absurd hval hwin
    | some t => exact t.rank_lt_maxRank
  have hrank_le : (applyLifts G vs (fun _ => ⊥) v).rank ≤ (leastProgressMeasure G v).rank :=
    ProgVal.rank_le_iff.mpr (hle_lpm v)
  have hmax_le : G.maxRank ≤ n := by
    have hsound := soundness_evenStrategy (leastProgressMeasure_isProgressMeasure G)
    let σE := evenStrategy G (leastProgressMeasure G)
    let σO : Fin n → Fin n := fun u => (G.outNeighbors u).min' (G.outNeighbors_nonempty u)
    have hOvalid : IsValidStrategyFor G .odd σO := fun u _ =>
      G.mem_outNeighbors.mp (Finset.min'_mem _ (G.outNeighbors_nonempty u))
    let π := inducedPlay G σE σO v
    obtain ⟨p, hp_ev, hinf, _⟩ := hsound.2 v hwin π
      (inducedPlay_valid hsound.1 hOvalid v) rfl (inducedPlay_conforms_even G _ _ v)
    obtain ⟨t, _, hpt⟩ := hinf 0
    have heven_v : Even (G.prio (π t)).val := hpt ▸ hp_ev
    rcases (by omega : d / 2 = 0 ∨ d / 2 = 1) with hk0 | hk1
    · have h1 : G.maxRank = 1 :=
        Finset.prod_eq_one fun j _ => absurd j.isLt (by omega)
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 => by subst hn0; exact Fin.elim0 v
      omega
    · have hprod : G.maxRank = G.oddCount ⟨0, by omega⟩ + 1 := by
        unfold ParityGame.maxRank
        have hcard : ∀ (k : ℕ) (hk : k = 1) (f : Fin k → ℕ),
            ∏ j : Fin k, f j = f ⟨0, by omega⟩ := fun k hk f => by
          subst hk; exact Fin.prod_univ_one f
        exact hcard (d / 2) hk1 (fun j => G.oddCount j + 1)
      have hne_odd : G.prio (π t) ≠ oddPrio d ⟨0, by omega⟩ := fun heq =>
        Nat.not_even_iff_odd.mpr (heq ▸ oddPrio_odd d ⟨0, by omega⟩) heven_v
      have hlt_card : G.oddCount ⟨0, by omega⟩ < n := by
        have hss : (Finset.univ.filter fun u : Fin n => G.prio u = oddPrio d ⟨0, by omega⟩) ⊂
            Finset.univ := (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
          ⟨π t, Finset.mem_univ _, by simp only [mem_filter, mem_univ, true_and]; exact hne_odd⟩
        simpa only [ParityGame.oddCount, Finset.card_univ, Fintype.card_fin] using
          Finset.card_lt_card hss
      omega
  omega

/-! #### 1-Player Even Parity Game Cycle-Detection Characterization & Computable Solver -/

/-- A 1-player Even parity game: every vertex is owned by Even. -/
@[expose] def IsOnePlayerEven (G : ParityGame n d) : Prop :=
  ∀ v : Fin n, G.owner v = .even

/-- `u` can reach `v` in `G` via a directed walk of length at most `k`. -/
@[expose] def ReachInLe (G : ParityGame n d) (u v : Fin n) (k : ℕ) : Prop :=
  ∃ m ≤ k, ∃ f : ℕ → Fin n, f 0 = u ∧ f m = v ∧ ∀ i < m, G.edge (f i) (f (i + 1)) = true

/-- Vertex `c` has even priority `p` and lies on a nonempty directed cycle of length `L` with
`1 ≤ L ≤ n` whose vertices all have priority `≤ p`. -/
@[expose] def HasBoundedEvenCycle (G : ParityGame n d) (c : Fin n) : Prop :=
  Even (G.prio c).val ∧
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ n ∧
      ∃ f : ℕ → Fin n, f 0 = c ∧ f L = c ∧
        (∀ i < L, G.edge (f i) (f (i + 1)) = true) ∧
        (∀ i ≤ L, G.prio (f i) ≤ G.prio c)

private theorem fin_pigeonhole_lt {m : ℕ} (hm : n ≤ m) (f : ℕ → Fin n) :
    ∃ a b : ℕ, a < b ∧ b ≤ m ∧ f a = f b := by
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (m + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hfab⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (m + 1) => f i.val) hcard
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab.symm hfab.symm
      (by have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega)
  exact ⟨a.val, b.val, hlt, Nat.le_of_lt_succ b.isLt, hfab⟩

private theorem reachInLe_shorten {G : ParityGame n d} {P : Fin n → Prop}
    {u v : Fin n} {m : ℕ} {f : ℕ → Fin n} (hf0 : f 0 = u) (hfm : f m = v)
    (hE : ∀ i < m, G.edge (f i) (f (i + 1)) = true) (hP : ∀ i ≤ m, P (f i)) :
    ∃ m' < n, ∃ g : ℕ → Fin n, g 0 = u ∧ g m' = v ∧
      (∀ i < m', G.edge (g i) (g (i + 1)) = true) ∧ (∀ i ≤ m', P (g i)) := by
  classical
  have hex : ∃ k : ℕ, ∃ g : ℕ → Fin n, g 0 = u ∧ g k = v ∧
      (∀ i < k, G.edge (g i) (g (i + 1)) = true) ∧ (∀ i ≤ k, P (g i)) :=
    ⟨m, f, hf0, hfm, hE, hP⟩
  let k := Nat.find hex
  obtain ⟨g, hg0, hgk, hgE, hgP⟩ := Nat.find_spec hex
  have hk_lt : k < n := by
    by_contra hge
    obtain ⟨a, b, hlt, hbk_le, hgab⟩ := fin_pigeonhole_lt (by omega : n ≤ k) g
    let k' := k - (b - a)
    let g' : ℕ → Fin n := fun i => if i ≤ a then g i else g (i + (b - a))
    have hg'k : g' k' = v := by
      simp only [g']; split_ifs with hle
      · have hbk : b = k := by omega
        have hak' : k' = a := by omega
        rw [hak', hgab, hbk, hgk]
      · have hadd : k' + (b - a) = k := by omega
        rw [hadd, hgk]
    have hg'E : ∀ i < k', G.edge (g' i) (g' (i + 1)) = true := by
      intro i hi
      by_cases hia : i < a
      · simp only [g', le_of_lt hia, Nat.succ_le_of_lt hia, ↓reduceIte]; exact hgE i (by omega)
      · by_cases hieq : i = a
        · rw [hieq]
          simp only [g', le_rfl, not_le_of_gt (Nat.lt_succ_self a), ↓reduceIte]
          have hadd : a + 1 + (b - a) = b + 1 := by omega
          rw [hadd, hgab]; exact hgE b (by omega)
        · have h1 : ¬ (i ≤ a) := by omega
          have h2 : ¬ (i + 1 ≤ a) := by omega
          simp only [g', h1, h2, ↓reduceIte]
          have hadd : i + 1 + (b - a) = i + (b - a) + 1 := by omega
          rw [hadd]; exact hgE (i + (b - a)) (by omega)
    have hg'P : ∀ i ≤ k', P (g' i) := fun i hi => by
      simp only [g']; split_ifs <;> exact hgP _ (by omega)
    exact Nat.find_min hex (by omega : k' < k)
      ⟨g', by simp only [g', Nat.zero_le, ↓reduceIte, hg0], hg'k, hg'E, hg'P⟩
  exact ⟨k, hk_lt, g, hg0, hgk, hgE, hgP⟩

private theorem onePlayerEven_win_imp_evenCycle {G : ParityGame n d} (h1 : IsOnePlayerEven G)
    {v₀ : Fin n} (hne : leastProgressMeasure G v₀ ≠ ⊤) :
    ∃ c : Fin n, ReachInLe G v₀ c (n - 1) ∧ HasBoundedEvenCycle G c := by
  have hsound := soundness_evenStrategy (leastProgressMeasure_isProgressMeasure G)
  let σ := evenStrategy G (leastProgressMeasure G)
  let π : ℕ → Fin n := fun t => σ^[t] v₀
  have hvalid : IsValidPlay G π := fun t => by
    simp only [π, Function.iterate_succ_apply']; exact hsound.1 _ (h1 _)
  have hwin : EvenWinsPlay G π :=
    hsound.2 v₀ hne π hvalid rfl (fun t _ => by simp only [π, Function.iterate_succ_apply', σ])
  obtain ⟨a, b, hlt, hbn, hπab⟩ := fin_pigeonhole_lt le_rfl π
  let L := b - a
  have hL1 : 1 ≤ L := by omega
  have hper : ∀ k : ℕ, π (a + k) = π (a + k % L) := by
    have hstep_per : ∀ t : ℕ, π (a + L + t) = π (a + t) := fun t => by
      induction t with
      | zero => simpa only [add_zero, show a + L = b by omega] using hπab.symm
      | succ t ih => simp only [π, ← Nat.add_assoc, Function.iterate_succ_apply'] at ih ⊢; rw [ih]
    intro k
    induction k using Nat.strongRecOn with
    | ind k ihk =>
      by_cases hkL : k < L
      · rw [Nat.mod_eq_of_lt hkL]
      · have heq2 : k % L = (k - L) % L := by
          conv_lhs => rw [show k = (k - L) + L by omega, Nat.add_mod_right]
        rw [show a + k = a + L + (k - L) by omega, hstep_per (k - L), ihk (k - L) (by omega), heq2]
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin L => G.prio (π (a + i.val))) ⟨⟨0, hL1⟩, Finset.mem_univ _⟩
  let c := π (a + imax.val)
  have hdom : IsDominantPrio G π (G.prio c) := by
    refine ⟨fun T => ⟨a + ((T + 1) * L + imax.val), by nlinarith, ?_⟩, a, fun t ht => ?_⟩
    · rw [hper, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt imax.isLt]
    · rw [show t = a + (t - a) by omega, hper]
      exact himax ⟨(t - a) % L, Nat.mod_lt _ hL1⟩ (Finset.mem_univ _)
  obtain ⟨p, hp_ev, hp_dom⟩ := hwin
  have hc_ev : Even (G.prio c).val :=
    ((exists_unique_dominantPrio G π).unique hdom hp_dom).symm ▸ hp_ev
  obtain ⟨m', hm', g, hg0, hgm', hgE, _⟩ := reachInLe_shorten (P := fun _ => True)
    (u := v₀) (v := c) (m := a + imax.val) (f := π) rfl rfl
    (fun i _ => hvalid i) (fun _ _ => trivial)
  refine ⟨c, ⟨m', by omega, g, hg0, hgm', hgE⟩, hc_ev, L, hL1, by omega,
    fun i => π (a + imax.val + i), by simp only [add_zero, c], ?_,
    fun i _ => hvalid (a + imax.val + i), fun i _ => ?_⟩
  · dsimp only
    rw [show a + imax.val + L = a + (imax.val + L) by omega, hper, Nat.add_mod_right,
      Nat.mod_eq_of_lt imax.isLt]
  · dsimp only
    rw [show a + imax.val + i = a + (imax.val + i) by omega, hper]
    exact himax ⟨(imax.val + i) % L, Nat.mod_lt _ hL1⟩ (Finset.mem_univ _)

private theorem onePlayerEven_evenCycle_imp_win {G : ParityGame n d} (h1 : IsOnePlayerEven G)
    {v₀ : Fin n} (h : ∃ c : Fin n, ReachInLe G v₀ c (n - 1) ∧ HasBoundedEvenCycle G c) :
    leastProgressMeasure G v₀ ≠ ⊤ := by
  rcases h with ⟨c, ⟨m, _, g, hg0, hgm, hgE⟩, hc_ev, L, hL1, _, f, hf0, hfL, hfE, hfP⟩
  intro heq_top
  obtain ⟨σO, hO⟩ := completeness_oddStrategy G
  let π : ℕ → Fin n := fun t => if t < m then g t else f ((t - m) % L)
  have hvalid : IsValidPlay G π := by
    intro t
    by_cases ht : t + 1 < m
    · have htm : t < m := by omega
      simp only [π, htm, ht, ↓reduceIte]; exact hgE t htm
    · by_cases htm : t < m
      · have heq : t + 1 = m := by omega
        simp only [π, htm, ht, ↓reduceIte]
        rw [heq, Nat.sub_self, Nat.zero_mod, hf0, ← hgm, ← heq]; exact hgE t htm
      · simp only [π, htm, ht, ↓reduceIte, show t + 1 - m = t - m + 1 by omega]
        by_cases hlast : (t - m) % L = L - 1
        · have hnext : (t - m + 1) % L = 0 := by
            rw [← nat_add_one_mod, hlast, Nat.sub_add_cancel hL1, Nat.mod_self]
          rw [hlast, hnext, hf0, ← hfL]
          have hstep := hfE (L - 1) (by omega)
          rwa [Nat.sub_add_cancel hL1] at hstep
        · have hlt_mod := Nat.mod_lt (t - m) hL1
          have hnext : (t - m + 1) % L = (t - m) % L + 1 := by
            rw [← nat_add_one_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hnext]; exact hfE ((t - m) % L) hlt_mod
  have hπ0 : π 0 = v₀ := by
    simp only [π]; split_ifs with h0
    · exact hg0
    · have hm0 : m = 0 := by omega
      rw [Nat.zero_sub, Nat.zero_mod, hf0, ← hgm, hm0, hg0]
  have hconfO : ConformsTo G .odd σO π := fun t hown =>
    absurd ((h1 (π t)).symm.trans hown) (by decide)
  have hOdd : OddWinsPlay G π := hO.2 v₀ heq_top π hvalid hπ0 hconfO
  have hdom : IsDominantPrio G π (G.prio c) :=
    ⟨fun T => ⟨m + (T + 1) * L, by nlinarith, by
      have hnot : ¬ (m + (T + 1) * L < m) := by omega
      simp only [π, hnot, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mul_mod_left, hf0]⟩,
     m, fun t ht => by
      simp only [π, not_lt_of_ge ht, ↓reduceIte]
      exact hfP ((t - m) % L) (le_of_lt (Nat.mod_lt _ hL1))⟩
  exact (evenWinsPlay_iff_not_oddWinsPlay G π).mp ⟨G.prio c, hc_ev, hdom⟩ hOdd

/-- Exact cycle-detection characterization for 1-player Even parity games:
Even wins from `v₀` (equivalently `leastProgressMeasure G v₀ ≠ ⊤`) iff `v₀` can reach in
`< n` steps a vertex `c` lying on an even-dominated cycle of length `1 ≤ L ≤ n`. -/
theorem onePlayerEven_win_iff_evenCycle {G : ParityGame n d} (h1 : IsOnePlayerEven G) (v₀ : Fin n) :
    leastProgressMeasure G v₀ ≠ ⊤ ↔
      ∃ c : Fin n, ReachInLe G v₀ c (n - 1) ∧ HasBoundedEvenCycle G c :=
  ⟨onePlayerEven_win_imp_evenCycle h1, onePlayerEven_evenCycle_imp_win h1⟩

/-- Generic computable one-step backward reachability restricted to vertices satisfying `P`. -/
@[expose] def predBackStep (G : ParityGame n d) (P : Fin n → Bool) (S : Fin n → Bool) :
    Fin n → Bool :=
  fun u => S u || (P u && (List.finRange n).any fun w => G.edge u w && S w)

/-- Computable test whether vertex `c` has even priority and reaches itself in `1 .. n + 1` steps
within `{u | G.prio u ≤ G.prio c}` (equivalently `1 .. n` steps by pigeonhole). -/
@[expose] def hasEvenCycleAt (G : ParityGame n d) (c : Fin n) : Bool :=
  if (G.prio c).val % 2 = 0 then
    let init : Fin n → Bool := fun u => decide (G.prio u ≤ G.prio c) && G.edge u c
    ((predBackStep G fun u => decide (G.prio u ≤ G.prio c))^[n] init) c
  else false

/-- Computable reference solver for 1-player Even parity games via `≤ n`-step backward
reachability from bounded even-dominated cycles. Carries a correctness proof only
(`onePlayerEvenSolve_iff_leastProgressMeasure`), with no machine running-time bound. -/
@[expose] def onePlayerEvenSolve (G : ParityGame n d) : Fin n → Bool :=
  (predBackStep G fun _ => true)^[n] (hasEvenCycleAt G)

private theorem predBackStep_iter_iff (G : ParityGame n d) (P init : Fin n → Bool) (k : ℕ)
    (u : Fin n) :
    ((predBackStep G P)^[k] init) u = true ↔
      ∃ m ≤ k, ∃ f : ℕ → Fin n, f 0 = u ∧ init (f m) = true ∧
        (∀ i < m, P (f i) = true ∧ G.edge (f i) (f (i + 1)) = true) := by
  induction k generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine ⟨fun h => ⟨0, le_rfl, fun _ => u, rfl, h, fun i hi => by omega⟩, ?_⟩
    rintro ⟨m, hm, f, hf0, hfm, _⟩
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0; simpa only [hf0] using hfm
  | succ k ih =>
    rw [Function.iterate_succ_apply' (predBackStep G P) k]
    simp only [predBackStep, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      List.mem_finRange, true_and]
    constructor
    · rintro (hprev | ⟨hPu, w, hvw, hwprev⟩)
      · obtain ⟨m, hm, f, hf0, hfm, hfstep⟩ := (ih u).mp hprev
        exact ⟨m, by omega, f, hf0, hfm, hfstep⟩
      · obtain ⟨m, hm, f, hf0, hfm, hfstep⟩ := (ih w).mp hwprev
        refine ⟨m + 1, by omega, fun i => match i with | 0 => u | r + 1 => f r, rfl, hfm,
          fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨hPu, by simpa only [hf0] using hvw⟩
        | succ r => exact hfstep r (by omega)
    · rintro ⟨m, hm, f, hf0, hfm, hfstep⟩
      cases m with
      | zero => exact Or.inl ((ih u).mpr ⟨0, Nat.zero_le k, f, hf0, hfm, fun i hi => by omega⟩)
      | succ m' =>
        obtain ⟨hPu, hvw⟩ := hfstep 0 (Nat.succ_pos m')
        exact Or.inr ⟨hf0 ▸ hPu, f 1, hf0 ▸ hvw,
          (ih (f 1)).mpr ⟨m', by omega, fun i => f (i + 1), rfl, hfm,
            fun i hi => hfstep (i + 1) (by omega)⟩⟩

private theorem hasEvenCycleAt_iff (G : ParityGame n d) (c : Fin n) :
    hasEvenCycleAt G c = true ↔ HasBoundedEvenCycle G c := by
  unfold hasEvenCycleAt HasBoundedEvenCycle
  by_cases hev : Even (G.prio c).val
  · have hmod : (G.prio c).val % 2 = 0 := Nat.even_iff.mp hev
    simp only [hmod, ↓reduceIte, predBackStep_iter_iff, hev, true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨m, _, f, hf0, ⟨hpm, hm_edge⟩, hfstep⟩
      obtain ⟨m', hm', g, hg0, hgm', hgE, hgP⟩ :=
        reachInLe_shorten (P := fun x => G.prio x ≤ G.prio c) (u := c) (v := f m) (m := m) (f := f)
          hf0 rfl (fun i hi => (hfstep i hi).2)
          (fun i hi => by
            rcases lt_or_eq_of_le hi with hlt | rfl
            · exact (hfstep i hlt).1
            · exact hpm)
      refine ⟨m' + 1, by omega, by omega, fun i => if i ≤ m' then g i else c,
        by simp only [Nat.zero_le, ↓reduceIte, hg0],
        by simp only [not_le_of_gt (Nat.lt_succ_self m'), ↓reduceIte],
        fun i hi => ?_, fun i _ => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · simp only [le_of_lt hlt, Nat.succ_le_of_lt hlt, ↓reduceIte]; exact hgE i hlt
        · subst heq
          simp only [le_rfl, not_le_of_gt (Nat.lt_succ_self i), ↓reduceIte, hgm']
          exact hm_edge
      · dsimp only
        split_ifs with hle
        · exact hgP i hle
        · exact le_rfl
    · rintro ⟨L, hL1, hLn, f, hf0, hfL, hfE, hfP⟩
      refine ⟨L - 1, by omega, f, hf0, ⟨hfP (L - 1) (by omega), ?_⟩,
        fun i hi => ⟨hfP i (by omega), hfE i (by omega)⟩⟩
      have hstep := hfE (L - 1) (by omega)
      rwa [Nat.sub_add_cancel hL1, hfL] at hstep
  · have hmod : ¬ ((G.prio c).val % 2 = 0) := fun h0 => hev (Nat.even_iff.mpr h0)
    simp only [hmod, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    exact fun h => absurd h hev

/-- Correctness of the computable 1-player Even parity game cycle-detection solver:
`onePlayerEvenSolve G v = true ↔ leastProgressMeasure G v ≠ ⊤`. -/
theorem onePlayerEvenSolve_iff_leastProgressMeasure {G : ParityGame n d} (h1 : IsOnePlayerEven G)
    (v : Fin n) :
    onePlayerEvenSolve G v = true ↔ leastProgressMeasure G v ≠ ⊤ := by
  rw [onePlayerEven_win_iff_evenCycle h1 v, onePlayerEvenSolve, predBackStep_iter_iff]
  constructor
  · rintro ⟨m, _, f, hf0, hfm, hfstep⟩
    have hc : HasBoundedEvenCycle G (f m) := (hasEvenCycleAt_iff G (f m)).mp hfm
    obtain ⟨m', hm', g, hg0, hgm', hgE, _⟩ := reachInLe_shorten (P := fun _ => True) hf0 rfl
      (fun i hi => (hfstep i hi).2) (fun _ _ => trivial)
    exact ⟨f m, ⟨m', by omega, g, hg0, hgm', hgE⟩, hc⟩
  · rintro ⟨c, ⟨m, hm, f, hf0, hfm, hfE⟩, hc⟩
    exact ⟨m, by omega, f, hf0, hfm.symm ▸ (hasEvenCycleAt_iff G c).mpr hc,
      fun i hi => ⟨rfl, hfE i hi⟩⟩

end Cslib.Algorithms.Games.ParitySPM
