/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Games
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.AnonDDHCouple
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.AnonTagProps
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adaptive Signer Anonymity of Salted Traceable Ring Signatures in `BF-ROM` and `AI-ROM`

This module proves concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` adaptive `qSign`-signing-query
distinct-issue signer-anonymity reduction steps for the salted Fujisaki-Suzuki traceable ring
signature:

* `saltedTrsAnonDDHGame`: trapdoor-free DDH game indexed by `real side : Bool` (returning
  `PMF.pure false` when `n = 0`). Samples a fresh salt `a`, a challenge signer slot `jStar : Fin n`,
  a challenge tag-query slot `idxStar : Fin ((qSign + 1) * (T + 1))`, and scalars `x, y, z` in
  `ZMod q`, embeds `pkStar = x * g` at `ring jStar`, answers the `idxStar`-th distinct `H_1` query
  with `Y = y * g` (never revealing `x`, `y`, or `z`), simulates all non-challenge signing queries
  via special-HVZK, and on the challenge query for `jStar` at slot `idxStar` uses
  `Z = (x * y) * g` (`real = true`) or `Z = z * g` (`real = false`).
* `bfrom_saltedTrsAnon_le`: for cyclic prime-order `(G, g)` (`Bijective (w => w * g)`) with `n < q`,
  `Adv(saltedTrsAnonExperiment false, saltedTrsAnonExperiment true) <=`
  `  (1 + 2 * loss) * P / |Salt| + 2 * (qSign + 1) * (qSign + 1 + (qSign + 2) * T) / q +`
  `  loss * (Adv(DDH true false, DDH false false) + Adv(DDH true true, DDH false true))`
  where `loss = n * (qSign + 1) * (T + 1)` (with `0` loss when `n = 0`).
* `airom_saltedTrsAnon_le_of_ddh_le`, `airom_saltedTrsAnon_zero_le_of_ddh_le`,
  `negligible_airom_saltedTrsAnon_of_ddh_le`: concrete `(S, T)`-`AI-ROM` reduction step (`1 <= P`,
  `0 < slack`), junk-free `S = 0` pure-ROM corollary, and sharp `Filter.Eventually` `Negligible`
  lift at the single balanced budget `trsDistBudget (S k) (T_exp k) (Fintype.card (Salt k)) k`
  where `T_exp k = (qSign k + 2) * T k + 3 * (qSign k + 1)`.

## Scope disclosure (intermediate reduction steps)

These conditional `AI-ROM` and asymptotic bounds are reduction steps, not standalone computational
DDH security theorems: `AIROMAdversary` is computationally unbounded (query-bounded only, without an
adversary efficiency class or reduction efficiency certificate), and each conditional theorem
assumes a uniform bound directly on the proof-built `saltedTrsAnonDDHGame`. Standalone
computational DDH anonymity for salted TRS in `AI-ROM` remains open (tracked in #25914).
Moreover, for general `T >= 1` online adversaries, a non-trivial `hDDH` bound requires `P < q`.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Trapdoor-Free DDH Game -/

/-- Trapdoor-free DDH game for adaptive distinct-issue signer anonymity of salted TRS.
For `n > 0`, samples `a`, `jStar : Fin n`, `idxStar : Fin ((qSign + 1) * (T + 1))`, and
`x, y, z <- ZMod q`, passes only `(ring, Y = y * g, Z = if real then (x * y) * g else z * g)`
(never `x`, `y`, or `z`) to `anonDDHPreLoop` for challenge bit `side`. Returns `PMF.pure false` when
`n = 0`. Carries no adversary or distinguisher efficiency certificate (#25914). -/
public noncomputable def saltedTrsAnonDDHGame {Salt Issue M G State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Issue] [DecidableEq Issue]
    [Fintype M] [DecidableEq M] [AddCommGroup G] [Fintype G] [DecidableEq G] {P : ℕ}
    (q n : ℕ) [Module (ZMod q) G] [Fact q.Prime] (g : G) (qSign T : ℕ) (real side : Bool)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) : Game :=
  if hn : 0 < n then
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    (PMF.uniformOfFintype Salt).bind (anonDDHOfSalt g qSign T real side O B)
  else PMF.pure false

/-! ### Internal Per-Salt Anonymity Combining Lemma -/

section AnonBounds

variable {Salt Issue M G State : Type} {q n : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Issue] [Fintype M] [DecidableEq M]
  [Fintype G] [DecidableEq G] in
private theorem saltedTrsAnonPreLoop_zero_ring (g : G) (a : Salt) (sk : Fin 0 → ZMod q)
    (B : SaltedTRSAnonOnline Salt Issue M G State q 0) :
    ∀ r seen st, saltedTrsAnonPreLoop g false a sk B r seen st =
      saltedTrsAnonPreLoop g true a sk B r seen st
  | r, seen, st => by
    rw [saltedTrsAnonPreLoop, saltedTrsAnonPreLoop]
    refine congrArg (B ⟨a, fun j => sk j • g, st⟩ >>= ·) (funext fun act => ?_)
    cases act with
    | guess => rfl
    | challenge _ j₀ => exact Fin.elim0 j₀
    | sign _ j => exact Fin.elim0 j

private noncomputable def anonTagMix {P : ℕ} (g : G) (qSign : ℕ) (real side : Bool)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (a : Salt) :
    PMF (Bool × Option (Fin n × ℕ)) :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun sk =>
    O.toPMF.bind fun H₀ =>
      (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
          (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
            ProbComp.eval ((anonTagPreLoop real side g a (fun j => sk j • g) H₀ h1s f₁ B
              qSign [] none [] []).run fun t => pure (h1 t))

private theorem abs_bind_sub_le {α : Type} [Finite α] (μ : PMF α) (f g : α → PMF Bool) {ε : ℝ}
    (h : ∀ x, |Pr[f x] - Pr[g x]| ≤ ε) :
    |Pr[μ.bind f] - Pr[μ.bind g]| ≤ ε := by
  have := Fintype.ofFinite α
  rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hr : ∑ x : α, |(μ x).toReal * Pr[f x] - (μ x).toReal * Pr[g x]| =
      ∑ x : α, (μ x).toReal * |Pr[f x] - Pr[g x]| :=
    Finset.sum_congr rfl fun x _ => by rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [hr]
  exact Probability.PMF.sum_mul_le μ _ ε h

omit [Nonempty Salt] in
private theorem anon_hvzk_salt_le {P T : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (qSign : ℕ) (side : Bool)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    {a : Salt} (ha : ∀ d ∈ O.fixed, d.1 ≠ a) :
    |Pr[evalAgainstOracle O.toPMF (saltedTrsAnonBody g side qSign B a)] -
      Pr[(anonTagMix g qSign true side O B a).map Prod.fst]| ≤
      (((qSign + 1) * (qSign + 1 + (qSign + 2) * T) : ℕ) : ℝ) / (q : ℝ) := by
  simp only [evalAgainstOracle, saltedTrsAnonBody, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform, anonTagMix, PMF.map_bind]
  rw [PMF.bind_comm]
  refine abs_bind_sub_le _ _ _ fun sk => ?_
  rw [bind_resample_tag_chal hg O ha]
  refine abs_bind_sub_le _ _ _ fun H₀ =>
    abs_bind_sub_le _ _ _ fun h1 => abs_bind_sub_le _ _ _ fun h1s =>
      abs_bind_sub_le _ _ _ fun f₁ => ?_
  have h := adv_anonReal_anonTag_le hnq hg side a sk H₀ h1 h1s f₁ hB qSign
  dsimp only at h
  rwa [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at h

omit [Nonempty Salt] in
private theorem anonTagMix_diff_eq {P T : ℕ} [NeZero n] (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (qSign : ℕ) (side : Bool)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) :
    Pr[(anonTagMix g qSign true side O B a).map Prod.fst] -
      Pr[(anonTagMix g qSign false side O B a).map Prod.fst] =
      ((n * anonTagSlots qSign T : ℕ) : ℝ) *
        (Pr[anonDDHOfSalt g qSign T true side O B a] -
          Pr[anonDDHOfSalt g qSign T false side O B a]) := by
  have hlt (real : Bool) (b : Bool) (j : Fin n) (k : ℕ)
      (hm : (b, some (j, k)) ∈ (anonTagMix g qSign real side O B a).support) :
      k < anonTagSlots qSign T := by
    simp only [anonTagMix, PMF.mem_support_bind_iff] at hm
    obtain ⟨sk, -, H₀, -, h1, -, h1s, -, f₁, -, hs⟩ := hm
    simpa [anonTagSlots] using
      anonTagPre_idx_lt real side g a _ H₀ h1 h1s f₁ hB qSign [] none [] [] hs
  have hslot (real : Bool) :
      ((PMF.uniformOfFintype (Fin n)).bind fun jStar =>
        (PMF.uniformOfFintype (Fin (anonTagSlots qSign T))).bind fun idxStar =>
          (anonTagMix g qSign real side O B a).map
            (fun | (b, opt) => b && decide (opt = some (jStar, idxStar.val)))) =
        anonDDHOfSalt g qSign T real side O B a := by
    refine congrArg (PMF.bind _) (funext fun jStar =>
      congrArg (PMF.bind _) (funext fun idxStar => ?_))
    simpa only [anonTagMix, PMF.map_bind] using
      ddh_slot_eq_tag hnq hg qSign real side O hB a jStar idxStar
  have hnone : (anonTagMix g qSign true side O B a).map (fun | (b, opt) => b && opt.isNone) =
      (anonTagMix g qSign false side O B a).map (fun | (b, opt) => b && opt.isNone) := by
    simp only [anonTagMix, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
        congrArg (PMF.bind _) (funext fun _ =>
          anonTagPre_none_eq side g a _ _ _ _ _ _ qSign [] none [] [])))))
  have hs1 := pmf_sum_tag_slots (anonTagMix g qSign true side O B a) (hlt true)
  have hs0 := pmf_sum_tag_slots (anonTagMix g qSign false side O B a) (hlt false)
  rw [hslot true] at hs1; rw [hslot false, ← hnone] at hs0
  linarith

private theorem abs_pmf_sub_le_one (p₁ p₂ : PMF Bool) : |Pr[p₁] - Pr[p₂]| ≤ 1 := by
  have h1 : Pr[p₁] ≤ 1 := Probability.PMF.toReal_apply_le_one p₁ true
  have h2 : Pr[p₂] ≤ 1 := Probability.PMF.toReal_apply_le_one p₂ true
  have h3 : 0 ≤ Pr[p₁] := ENNReal.toReal_nonneg
  have h4 : 0 ≤ Pr[p₂] := ENNReal.toReal_nonneg
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem abs_sum_split_bad {α : Type} [Fintype α] [DecidableEq α] (bad : Finset α)
    (dR d₀ d₁ : α → ℝ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hb : ∀ a ∈ bad, |dR a| ≤ 1) (hg : ∀ a ∉ bad, |dR a - L * (d₀ a - d₁ a)| ≤ ε) :
    |∑ a : α, dR a| ≤ (bad.card : ℝ) + (Fintype.card α : ℝ) * ε +
      L * (|∑ a : α, if a ∈ bad then 0 else d₀ a| + |∑ a : α, if a ∈ bad then 0 else d₁ a|) := by
  let r (a : α) := if a ∈ bad then dR a else dR a - L * (d₀ a - d₁ a)
  let s₀ := ∑ a : α, if a ∈ bad then (0 : ℝ) else d₀ a
  let s₁ := ∑ a : α, if a ∈ bad then (0 : ℝ) else d₁ a
  have hdec : ∑ a : α, dR a = (∑ a : α, r a) + L * s₀ - L * s₁ := by
    simp_rw [s₀, s₁, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by dsimp only [r]; split_ifs <;> ring
  have hrem : |∑ a : α, r a| ≤ (bad.card : ℝ) + (Fintype.card α : ℝ) * ε :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun a => (if a ∈ bad then (1 : ℝ) else 0) + ε) fun a _ => by
        dsimp only [r]
        split_ifs with ha
        · linarith [hb a ha]
        · linarith [hg a ha]).trans_eq
        (by simp [Finset.sum_add_distrib, Finset.sum_ite_mem])
  rw [hdec]
  have ha1 := abs_sub ((∑ a : α, r a) + L * s₀) (L * s₁)
  have ha2 := abs_add_le (∑ a : α, r a) (L * s₀)
  rw [abs_mul, abs_of_nonneg hL] at ha1 ha2
  linarith

private theorem avg_ddh_diff_le [NeZero n] {P : ℕ} (g : G) (qSign T : ℕ) (side : Bool)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (bad : Finset Salt) :
    (Fintype.card Salt : ℝ)⁻¹ *
      |(∑ a : Salt, if a ∈ bad then (0 : ℝ) else
        Pr[anonDDHOfSalt g qSign T true side O B a] -
          Pr[anonDDHOfSalt g qSign T false side O B a])| ≤
      (Game.advantage
        ((PMF.uniformOfFintype Salt).bind (anonDDHOfSalt g qSign T true side O B))
        ((PMF.uniformOfFintype Salt).bind (anonDDHOfSalt g qSign T false side O B)) : ℝ) +
        (bad.card : ℝ) / (Fintype.card Salt : ℝ) := by
  have hS : (0 : ℝ) < Fintype.card Salt := Nat.cast_pos.mpr Fintype.card_pos
  have hadv : (Game.advantage
      ((PMF.uniformOfFintype Salt).bind (anonDDHOfSalt g qSign T true side O B))
      ((PMF.uniformOfFintype Salt).bind (anonDDHOfSalt g qSign T false side O B)) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ *
        |∑ a : Salt, (Pr[anonDDHOfSalt g qSign T true side O B a] -
          Pr[anonDDHOfSalt g qSign T false side O B a])| := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
    simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hS)]
  rw [hadv, div_eq_inv_mul, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let d (a : Salt) := Pr[anonDDHOfSalt g qSign T true side O B a] -
    Pr[anonDDHOfSalt g qSign T false side O B a]
  have hsplit : (∑ a : Salt, if a ∈ bad then (0 : ℝ) else d a) =
      (∑ a : Salt, d a) - (∑ a : Salt, if a ∈ bad then d a else 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have hb : |∑ a : Salt, if a ∈ bad then d a else 0| ≤ (bad.card : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun a => if a ∈ bad then (1 : ℝ) else 0) fun a _ => by
        by_cases ha : a ∈ bad
        · simpa only [ha, ↓reduceIte] using abs_pmf_sub_le_one _ _
        · simp [ha]).trans_eq (by simp [Finset.sum_ite_mem])
  rw [show (∑ a : Salt, if a ∈ bad then (0 : ℝ) else
      Pr[anonDDHOfSalt g qSign T true side O B a] -
        Pr[anonDDHOfSalt g qSign T false side O B a]) =
      (∑ a : Salt, d a) - (∑ a : Salt, if a ∈ bad then d a else 0) from hsplit]
  linarith [abs_sub (∑ a : Salt, d a) (∑ a : Salt, if a ∈ bad then d a else 0)]

/-- **Concrete `(P, T)`-`BF-ROM` adaptive distinct-issue signer-anonymity reduction.** -/
public theorem bfrom_saltedTrsAnon_le {P T : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (qSign : ℕ)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedTrsAnonExperiment q n g false qSign) B)
      (bfromGame O (saltedTrsAnonExperiment q n g true qSign) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((2 * ((qSign + 1) * (qSign + 1 + (qSign + 2) * T)) : ℕ) : ℝ) / (q : ℝ) +
        ((n * ((qSign + 1) * (T + 1)) : ℕ) : ℝ) *
          ((Game.advantage (saltedTrsAnonDDHGame q n g qSign T true false O B)
            (saltedTrsAnonDDHGame q n g qSign T false false O B) : ℝ) +
          (Game.advantage (saltedTrsAnonDDHGame q n g qSign T true true O B)
            (saltedTrsAnonDDHGame q n g qSign T false true O B) : ℝ)) +
        ((2 * (n * ((qSign + 1) * (T + 1))) : ℕ) : ℝ) * ((P : ℝ) / (Fintype.card Salt : ℝ)) := by
  by_cases hn : 0 < n
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    let bad := O.fixed.image Prod.fst
    have hS : (0 : ℝ) < Fintype.card Salt := Nat.cast_pos.mpr Fintype.card_pos
    let pR (s : Bool) (a : Salt) := Pr[evalAgainstOracle O.toPMF (saltedTrsAnonBody g s qSign B a)]
    let pT (r s : Bool) (a : Salt) := Pr[(anonTagMix g qSign r s O B a).map Prod.fst]
    let dD (s : Bool) (a : Salt) := Pr[anonDDHOfSalt g qSign T true s O B a] -
      Pr[anonDDHOfSalt g qSign T false s O B a]
    let loss := ((n * anonTagSlots qSign T : ℕ) : ℝ)
    let hvzk := (((qSign + 1) * (qSign + 1 + (qSign + 2) * T) : ℕ) : ℝ) / (q : ℝ)
    have hsum_le := abs_sum_split_bad bad (fun a => pR false a - pR true a) (dD false) (dD true)
      (L := loss) (ε := 2 * hvzk) (Nat.cast_nonneg _) (by positivity)
      (fun _ _ => abs_pmf_sub_le_one _ _) fun a ha => by
        have hfa : ∀ d ∈ O.fixed, d.1 ≠ a := fun d hd h => ha (Finset.mem_image.mpr ⟨d, hd, h⟩)
        have hideal : pT false false a = pT false true a :=
          congrArg (fun μ : PMF Bool => (μ true).toReal) (by
            simp only [anonTagMix, PMF.map_bind]
            simp_rw [fun sk H₀ h1 h1s f₁ =>
              anonTagPre_false_indep g a sk H₀ h1 h1s f₁ B qSign [] none [] []])
        have h0 := anon_hvzk_salt_le hnq hg qSign false O hB hfa
        have h1 := anon_hvzk_salt_le hnq hg qSign true O hB hfa
        rw [show pR false a - pR true a - loss * (dD false a - dD true a) =
            (pR false a - pT true false a) - (pR true a - pT true true a) from by
              dsimp only [pR, pT, dD, loss]
              linarith [anonTagMix_diff_eq hnq hg qSign false O hB a,
                anonTagMix_diff_eq hnq hg qSign true O hB a]]
        linarith [abs_sub (pR false a - pT true false a) (pR true a - pT true true a)]
    have hprob (s : Bool) : Pr[bfromGame O (saltedTrsAnonExperiment q n g s qSign) B] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, pR s a := by
      simp only [bfromGame, saltedTrsAnonExperiment, pR, evalAgainstOracle, run_bind, run_sample,
        ProbComp.eval_bind, ProbComp.eval_uniform]
      rw [PMF.bind_comm, Probability.PMF.bind_apply_toReal]
      simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Finset.mul_sum]
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hprob false,
      hprob true, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hS)]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hS.le)
    have hd0 := avg_ddh_diff_le g qSign T false O B bad
    have hd1 := avg_ddh_diff_le g qSign T true O B bad
    have hbp : (bad.card : ℝ) / (Fintype.card Salt : ℝ) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_image_le.trans O.card_le)) hS.le
    rw [mul_add, mul_add, inv_mul_cancel_left₀ hS.ne', mul_left_comm, mul_add] at hmul
    have hbi := (div_eq_inv_mul (bad.card : ℝ) (Fintype.card Salt : ℝ)).symm
    dsimp only [dD] at hmul
    simp only [saltedTrsAnonDDHGame, hn, ↓reduceDIte]
    rw [show ((2 * (n * ((qSign + 1) * (T + 1))) : ℕ) : ℝ) = 2 * loss from by
          simp only [loss, anonTagSlots, Nat.cast_mul, Nat.cast_ofNat],
        show ((2 * ((qSign + 1) * (qSign + 1 + (qSign + 2) * T)) : ℕ) : ℝ) / (q : ℝ) =
          2 * hvzk from by simp only [hvzk, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]]
    nlinarith [show 0 ≤ loss from Nat.cast_nonneg _]
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [show bfromGame O (saltedTrsAnonExperiment q 0 g false qSign) B =
        bfromGame O (saltedTrsAnonExperiment q 0 g true qSign) B from
      congrArg (bfromGame O · B) (funext fun _ => by
        simp only [saltedTrsAnonExperiment]
        exact congrArg _ (funext fun _ => by
          simp only [saltedTrsAnonBody, saltedTrsAnonPreLoop_zero_ring])),
      Game.advantage_self, NNReal.coe_zero]
    positivity

/-- **Concrete `(S, T)`-`AI-ROM` adaptive distinct-issue signer-anonymity reduction step** for any
`1 <= P` and `0 < slack`. Intermediate reduction step, not a standalone DDH theorem (#25914). -/
public theorem airom_saltedTrsAnon_le_of_ddh_le {S T P : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (qSign : ℕ)
    (A : SaltedTRSAnonAdversary Salt Issue M G State q n S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack epsDDH : ℝ} (hslack : 0 < slack)
    (hDDH : ∀ (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
      (σ : BitString S) (side : Bool),
      (Game.advantage (saltedTrsAnonDDHGame q n g qSign T true side O (A.online σ))
        (saltedTrsAnonDDHGame q n g qSign T false side O (A.online σ)) : ℝ) ≤ epsDDH) :
    let T_exp := (qSign + 2) * T + 3 * (qSign + 1)
    let M := n * ((qSign + 1) * (T + 1))
    (Game.advantage (saltedTrsAnonGame q n g false qSign A)
      (saltedTrsAnonGame q n g true qSign A) : ℝ) ≤
      (((1 + 2 * M : ℕ) : ℝ)) * ((P : ℝ) / (Fintype.card Salt : ℝ)) +
        ((2 * ((qSign + 1) * (qSign + 1 + (qSign + 2) * T)) : ℕ) : ℝ) / (q : ℝ) +
        ((2 * M : ℕ) : ℝ) * epsDDH +
        2 * Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedTrsAnonExperiment q n g false qSign)
    (saltedTrsAnonExperiment q n g true qSign)
    (fun _ hB => isQueryBounded_saltedTrsAnonExperiment g false hB)
    (fun _ hB => isQueryBounded_saltedTrsAnonExperiment g true hB) A hA hP hslack fun O σ => by
      have h := bfrom_saltedTrsAnon_le hnq hg qSign O (A.online σ) (hA.online_bounded σ)
      have hd0 := hDDH O σ false
      have hd1 := hDDH O σ true
      have hM : (0 : ℝ) ≤ ((n * ((qSign + 1) * (T + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h hM ⊢; nlinarith

/-- **Pure-ROM (`S = 0`) adaptive distinct-issue signer-anonymity reduction step.** Junk-free bound
without `P` or `slack`. Intermediate reduction step (#25914). -/
public theorem airom_saltedTrsAnon_zero_le_of_ddh_le {T : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (qSign : ℕ)
    (A : SaltedTRSAnonAdversary Salt Issue M G State q n 0) (hA : A.IsQueryBounded T)
    {epsDDH : ℝ}
    (hDDH : ∀ (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) 0)
      (side : Bool),
      (Game.advantage (saltedTrsAnonDDHGame q n g qSign T true side O (A.online Fin.elim0))
        (saltedTrsAnonDDHGame q n g qSign T false side O (A.online Fin.elim0)) : ℝ) ≤ epsDDH) :
    let M := n * ((qSign + 1) * (T + 1))
    (Game.advantage (saltedTrsAnonGame q n g false qSign A)
      (saltedTrsAnonGame q n g true qSign A) : ℝ) ≤
      ((2 * ((qSign + 1) * (qSign + 1 + (qSign + 2) * T)) : ℕ) : ℝ) / (q : ℝ) +
        ((2 * M : ℕ) : ℝ) * epsDDH := by
  let v₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q := fun _ => (0, 0)
  rw [saltedTrsAnonGame, saltedTrsAnonGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  have h := bfrom_saltedTrsAnon_le (P := 0) hnq hg qSign ⟨∅, le_rfl, v₀⟩
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  have hd0 := hDDH ⟨∅, le_rfl, v₀⟩ false
  have hd1 := hDDH ⟨∅, le_rfl, v₀⟩ true
  simp only [Nat.cast_zero, zero_div, zero_add, mul_zero, add_zero] at h
  have hM : (0 : ℝ) ≤ ((n * ((qSign + 1) * (T + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h hM ⊢; nlinarith

private theorem anon_zero_advice_lift {s T P : ℕ} (hs : s = 0) (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (qSign : ℕ)
    (A : SaltedTRSAnonAdversary Salt Issue M G State q n s) (hA : A.IsQueryBounded T) {b : ℝ≥0}
    (hd : ∀ (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
      (σ : BitString s) (side : Bool),
      Game.advantage (saltedTrsAnonDDHGame q n g qSign T true side O (A.online σ))
        (saltedTrsAnonDDHGame q n g qSign T false side O (A.online σ)) ≤ b) :
    (Game.advantage (saltedTrsAnonGame q n g false qSign A)
      (saltedTrsAnonGame q n g true qSign A) : ℝ) ≤
      ((2 * ((qSign + 1) * (qSign + 1 + (qSign + 2) * T)) : ℕ) : ℝ) / (q : ℝ) +
        ((2 * (n * ((qSign + 1) * (T + 1))) : ℕ) : ℝ) * (b : ℝ) := by
  subst hs
  refine airom_saltedTrsAnon_zero_le_of_ddh_le hnq hg qSign A hA fun O₀ side => ?_
  let O_P : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P :=
    ⟨O₀.fixed, O₀.card_le.trans (Nat.zero_le P), fun _ => (0, 0)⟩
  have hpmf : O₀.toPMF = O_P.toPMF := widenEmptyOracle_toPMF (P := P) O₀ (fun _ => (0, 0))
  have hgeq (real : Bool) : saltedTrsAnonDDHGame q n g qSign T real side O₀ (A.online Fin.elim0) =
      saltedTrsAnonDDHGame q n g qSign T real side O_P (A.online Fin.elim0) := by
    unfold saltedTrsAnonDDHGame
    exact dite_congr rfl (fun _ => congrArg (PMF.bind _) (funext fun _ => by
      simp only [anonDDHOfSalt, hpmf])) (fun _ => rfl)
  rw [hgeq true, hgeq false]
  exact_mod_cast hd O_P Fin.elim0 side

end AnonBounds

/-- **Asymptotic `AI-ROM` adaptive distinct-issue signer-anonymity reduction step** at the single
balanced budget `P* k = trsDistBudget (S k) T_exp k (Fintype.card (Salt k)) k` where
`T_exp k = (qSign k + 2) * T k + 3 * (qSign k + 1)`. Intermediate reduction step, not a standalone
computational DDH theorem (#25914). -/
public theorem negligible_airom_saltedTrsAnon_of_ddh_le
    {Salt Issue M G State : ℕ → Type} {q n S T qSign : ℕ → ℕ}
    [∀ k, Fintype (Salt k)] [∀ k, Nonempty (Salt k)] [∀ k, DecidableEq (Salt k)]
    [∀ k, Fintype (Issue k)] [∀ k, DecidableEq (Issue k)]
    [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    [∀ k, AddCommGroup (G k)] [∀ k, Fintype (G k)] [∀ k, DecidableEq (G k)]
    [∀ k, Module (ZMod (q k)) (G k)] [∀ k, Fact (q k).Prime]
    (g : ∀ k, G k) (hnq : ∀ᶠ k in Filter.atTop, n k < q k)
    (hg : ∀ᶠ k in Filter.atTop, Function.Bijective fun w : ZMod (q k) => w • g k)
    (hn : PolynomiallyBounded n) (hqSign : PolynomiallyBounded qSign) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun k => (S k : ℝ≥0) / (Fintype.card (Salt k) : ℝ≥0))
    (hq : Negligible fun k => (1 : ℝ≥0) / (q k : ℝ≥0))
    (A : ∀ k, SaltedTRSAnonAdversary (Salt k) (Issue k) (M k) (G k) (State k) (q k) (n k) (S k))
    (hA : ∀ᶠ k in Filter.atTop, (A k).IsQueryBounded (T k))
    {ddhBound : ℕ → ℝ≥0} (hddhNeg : Negligible ddhBound)
    (hDDH : ∀ᶠ k in Filter.atTop,
      let P := trsDistBudget (S k) ((qSign k + 2) * T k + 3 * (qSign k + 1))
        (Fintype.card (Salt k)) k
      ∀ (O : BitFixingOracle (SaltedTRSDomain (Salt k) (Issue k) (M k) (G k) (n k))
          (SaltedTRSOut (G k) (q k)) P) (σ : BitString (S k)) (side : Bool),
        Game.advantage (saltedTrsAnonDDHGame (q k) (n k) (g k) (qSign k) (T k) true side O
          ((A k).online σ))
          (saltedTrsAnonDDHGame (q k) (n k) (g k) (qSign k) (T k) false side O
            ((A k).online σ)) ≤ ddhBound k) :
    Negligible fun k =>
      Game.advantage (saltedTrsAnonGame (q k) (n k) (g k) false (qSign k) (A k))
        (saltedTrsAnonGame (q k) (n k) (g k) true (qSign k) (A k)) := by
  let T_exp : ℕ → ℕ := fun k => (qSign k + 2) * T k + 3 * (qSign k + 1)
  let loss : ℕ → ℕ := fun k => n k * ((qSign k + 1) * (T k + 1))
  let polyQ : ℕ → ℕ := fun k => 2 * ((qSign k + 1) * (qSign k + 1 + (qSign k + 2) * T k))
  have hT_exp : PolynomiallyBounded T_exp := by fun_prop
  have hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  have hloss : PolynomiallyBounded loss := by fun_prop
  let base : ℕ → ℝ≥0 := fun k =>
    (polyQ k : ℝ≥0) * ((1 : ℝ≥0) / (q k : ℝ≥0)) + ((2 * loss k : ℕ) : ℝ≥0) * ddhBound k
  have hbase : Negligible base := by negligible
  let P_star : ℕ → ℕ := fun k => trsDistBudget (S k) (T_exp k) (Fintype.card (Salt k)) k
  let saltTerm : ℕ → ℝ≥0 := fun k =>
    if S k = 0 then 0 else (P_star k : ℝ≥0) / (Fintype.card (Salt k) : ℝ≥0)
  have hsaltTerm : Negligible saltTerm := by
    refine negligible_trs_dist (S := S) (T_exp := T_exp)
      (saltCard := fun k => Fintype.card (Salt k)) hT_exp (fun _ => Fintype.card_pos) hSalt
      (by negligible : Negligible fun _ => (0 : ℝ≥0)) ?_ ?_
    · exact Filter.Eventually.of_forall fun k hS => by simp [saltTerm, hS]
    · exact Filter.Eventually.of_forall fun k hS1 => by
        have hS0 : S k ≠ 0 := Nat.one_le_iff_ne_zero.mp hS1
        simp only [saltTerm, P_star, hS0, ↓reduceIte, NNReal.coe_zero, NNReal.coe_div,
          NNReal.coe_natCast, add_zero]
        have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith [show 0 ≤ 2 * Real.log 2 * ((S k : ℝ) + ((k + 1 : ℕ) : ℝ)) * (T_exp k : ℝ) /
          (trsDistBudget (S k) (T_exp k) (Fintype.card (Salt k)) k : ℝ) by positivity,
          show 0 ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) by positivity]
  let rest : ℕ → ℝ≥0 := fun k => (2 * loss k : ℝ≥0) * saltTerm k + base k
  have hrest : Negligible rest := by negligible
  refine negligible_trs_dist (S := S) (T_exp := T_exp)
    (saltCard := fun k => Fintype.card (Salt k)) hT_exp (fun _ => Fintype.card_pos) hSalt hrest
    ?_ ?_
  · filter_upwards [hnq, hg, hA, hDDH] with k hnqk hgk hAk hdk hS0
    have h0 := anon_zero_advice_lift hS0 hnqk hgk (qSign k) (A k) hAk hdk
    simp only [rest, saltTerm, base, polyQ, loss, hS0, ↓reduceIte, mul_zero, zero_add,
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      mul_one_div]
    exact h0
  · filter_upwards [hnq, hg, hA, hDDH] with k hnqk hgk hAk hdk hS1
    have hS0 : S k ≠ 0 := Nat.one_le_iff_ne_zero.mp hS1
    have h := airom_saltedTrsAnon_le_of_ddh_le (P := P_star k) hnqk hgk (qSign k) (A k) hAk
      (Nat.succ_pos _) (slack := ((k + 1 : ℕ) : ℝ)) (by positivity) (epsDDH := (ddhBound k : ℝ))
      fun O σ side => by exact_mod_cast hdk O σ side
    simp only [rest, saltTerm, base, polyQ, loss, T_exp, P_star, hS0, ↓reduceIte, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast, NNReal.coe_ofNat,
      mul_one_div, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h ⊢
    linarith

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
