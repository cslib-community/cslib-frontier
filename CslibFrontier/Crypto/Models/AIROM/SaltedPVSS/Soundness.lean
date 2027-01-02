/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Games
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.UniqueBad
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Public Verifiability Soundness Bounds for Salted PVSS in `BF-ROM` and `AI-ROM`

Proves unconditional information-theoretic soundness bounds in `(P, T)`-`BF-ROM`,
`(S, T)`-`AI-ROM`, pure `S = 0` ROM, and asymptotic `Negligible` regimes for both:

1. **Malicious-dealer soundness (`saltedPvssDealSoundExp` / `saltedPvssDealSoundGame`)**:
   for `setup.g != 0` and any authorized verification set `s` (`Shamir.authorized setup.shamir s`),
   every `(P, T)`-`BF-ROM` dealer succeeds in passing verification on an invalid dealing
   (`not d.ValidOn pk s`) with probability at most `P / |Salt| + (T + 1) / q`.
2. **Malicious-decryptor soundness (`saltedPvssDecSoundExp` / `saltedPvssDecSoundGame`)**:
   for `pk != 0` and encrypted share `beta * pk`, every `(P, T)`-`BF-ROM` decryptor succeeds in
   passing verification on a wrong decrypted share (`decShare != beta * setup.h`) with probability
   at most `P / |Salt| + (T + 1) / q`.

Both bounds follow from the shared salted unique-bad-challenge cylinder bound
`Cslib.Crypto.AIROM.bfrom_salted_uniqueBad_le` over any unfixed salt slice, combined with special
soundness of Chaum-Pedersen DLEQ (`PVSS.extract_poly_of_dleq` and `PVSS.decShare_eq_of_dleq`).

## Main results

* `Cslib.Crypto.AIROM.SaltedPVSS.bfrom_saltedPvssDealSound_le`,
  `Cslib.Crypto.AIROM.SaltedPVSS.bfrom_saltedPvssDecSound_le`: concrete `(P, T)`-`BF-ROM` bounds.
* `Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssDealSound_le`,
  `Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssDealSound_le_two`,
  `Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssDealSound_zero_le`,
  `Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssDecSound_le`,
  `Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssDecSound_le_two`,
  `Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssDecSound_zero_le`: concrete `(S, T)`-`AI-ROM`
  and junk-free `S = 0` pure-ROM bounds.
* `Cslib.Crypto.AIROM.SaltedPVSS.negligible_airom_saltedPvssDealSound`,
  `Cslib.Crypto.AIROM.SaltedPVSS.negligible_airom_saltedPvssDecSound`: asymptotic `Negligible`
  soundness bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedPVSS

open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

/-! ### Concrete `(P, T)`-`BF-ROM` Soundness Bounds -/

section ConcreteBFROM

variable {q : ℕ} [Fact q.Prime] {Salt Party G : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]

private noncomputable def dealBadPred (setup : PVSS.Setup q Party G) (pk : Party → G)
    (s : Finset Party)
    (x : SaltedPVSSDealInput Party G setup.shamir.threshold ⊕ SaltedPVSSDecInput G)
    (c : ZMod q) : Bool :=
  open scoped Classical in match x with
  | Sum.inr _ => false
  | Sum.inl inp => decide (inp.pk = pk ∧ ¬ PVSS.Dealing.ValidOn pk ⟨inp.commit, inp.encShare⟩ s ∧
      ∀ i ∈ s, ∃ z : ZMod q, PVSS.dealCheck (Function.Embedding.refl (ZMod q)) setup pk
        ⟨inp.commit, inp.encShare⟩ i ⟨inp.proofCommit i, c, z⟩ = true)

omit [Fintype G] in
private theorem dealBadPred_unique (setup : PVSS.Setup q Party G) (hg : setup.g ≠ 0)
    (pk : Party → G) {s : Finset Party} (hs : Shamir.authorized setup.shamir s)
    (x : SaltedPVSSDealInput Party G setup.shamir.threshold ⊕ SaltedPVSSDecInput G)
    (c₁ c₂ : ZMod q) (h₁ : dealBadPred setup pk s x c₁ = true)
    (h₂ : dealBadPred setup pk s x c₂ = true) : c₁ = c₂ := by
  classical
  cases x with
  | inr _ => simp [dealBadPred] at h₁
  | inl inp =>
    simp only [dealBadPred, decide_eq_true_eq] at h₁ h₂
    obtain ⟨_, hnotValid, hcheck₁⟩ := h₁
    obtain ⟨_, _, hcheck₂⟩ := h₂
    by_contra hne
    let : NeZero q := ⟨Nat.Prime.ne_zero Fact.out⟩
    choose z₁ hz₁ using fun i : s => hcheck₁ i.val i.property
    choose z₂ hz₂ using fun i : s => hcheck₂ i.val i.property
    let d : PVSS.Dealing setup := ⟨inp.commit, inp.encShare⟩
    obtain ⟨a, ha, henc⟩ := PVSS.extract_poly_of_dleq (Function.Embedding.refl (ZMod q))
      setup pk d hs (fun i => ⟨inp.proofCommit i.val, c₁, z₁ i, c₂, z₂ i, hne⟩) fun i =>
        ⟨(PVSS.dealCheck_eq_accepts _ setup pk d i.val _).mp (hz₁ i),
         (PVSS.dealCheck_eq_accepts _ setup pk d i.val _).mp (hz₂ i)⟩
    exact hnotValid ⟨a, ha, henc hg⟩

/-- **BF-ROM Malicious-Dealer Soundness Bound.** For `setup.g != 0` and any authorized verification
set `s`, every `(P, T)`-`BF-ROM` malicious dealer passes verification on an invalid dealing
(`not d.ValidOn pk s`) with probability at most `P / |Salt| + (T + 1) / q`. -/
public theorem bfrom_saltedPvssDealSound_le {P T : ℕ} (setup : PVSS.Setup q Party G)
    (hg : setup.g ≠ 0) (pk : Party → G) {s : Finset Party}
    (hs : Shamir.authorized setup.shamir s)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G setup.shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSDealSoundOnline (Salt := Salt) setup)
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedPvssDealSoundExp setup pk s) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (q : ℝ) := by
  unfold saltedPvssDealSoundExp
  refine (bfrom_salted_uniqueBad_le O B hB
    (fun out => Sum.inl ⟨pk, out.fst.commit, out.fst.encShare, out.snd.commit⟩)
    (saltedPvssDealSoundWin setup pk s) (dealBadPred setup pk s)
    (fun ⟨d, π⟩ c hw => by
      simp only [saltedPvssDealSoundWin, decide_eq_true_eq] at hw
      simp only [dealBadPred, decide_eq_true_eq]
      exact ⟨trivial, hw.2, fun i hi => ⟨π.response i, hw.1 i hi⟩⟩)
    (dealBadPred_unique setup hg pk hs)).trans_eq (by simp only [ZMod.card])

private noncomputable def decBadPred (setup : PVSS.Setup q Party G) (pk : G) (β : ZMod q)
    (x : SaltedPVSSDealInput Party G setup.shamir.threshold ⊕ SaltedPVSSDecInput G)
    (c : ZMod q) : Bool :=
  open scoped Classical in match x with
  | Sum.inl _ => false
  | Sum.inr inp => decide (inp.pk = pk ∧ inp.encShare = β • pk ∧ inp.decShare ≠ β • setup.h ∧
      ∃ z : ZMod q, PVSS.decryptCheck (Function.Embedding.refl (ZMod q)) setup pk (β • pk)
        inp.decShare ⟨inp.proofCommit, c, z⟩ = true)

omit [DecidableEq Party] [Fintype G] in
private theorem decBadPred_unique (setup : PVSS.Setup q Party G) {pk : G} (hpk : pk ≠ 0)
    (β : ZMod q)
    (x : SaltedPVSSDealInput Party G setup.shamir.threshold ⊕ SaltedPVSSDecInput G)
    (c₁ c₂ : ZMod q) (h₁ : decBadPred setup pk β x c₁ = true)
    (h₂ : decBadPred setup pk β x c₂ = true) : c₁ = c₂ := by
  classical
  cases x with
  | inl _ => simp [decBadPred] at h₁
  | inr inp =>
    simp only [decBadPred, decide_eq_true_eq] at h₁ h₂
    obtain ⟨_, _, hne_dec, z₁, hz₁⟩ := h₁
    obtain ⟨_, _, _, z₂, hz₂⟩ := h₂
    by_contra hne
    let : NeZero q := ⟨Nat.Prime.ne_zero Fact.out⟩
    exact hne_dec <| PVSS.decShare_eq_of_dleq (Function.Embedding.refl (ZMod q)) setup hpk β
      (β • pk) inp.decShare rfl ⟨inp.proofCommit, c₁, z₁, c₂, z₂, hne⟩
      ⟨(PVSS.decryptCheck_eq_accepts _ setup pk (β • pk) inp.decShare _).mp hz₁,
       (PVSS.decryptCheck_eq_accepts _ setup pk (β • pk) inp.decShare _).mp hz₂⟩

/-- **BF-ROM Malicious-Decryptor Soundness Bound.** For `pk != 0` and encrypted share `beta * pk`,
every `(P, T)`-`BF-ROM` malicious decryptor passes verification on a wrong decrypted share
(`decShare != beta * setup.h`) with probability at most `P / |Salt| + (T + 1) / q`. -/
public theorem bfrom_saltedPvssDecSound_le {P T : ℕ} (setup : PVSS.Setup q Party G)
    {pk : G} (hpk : pk ≠ 0) (β : ZMod q)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G setup.shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSDecSoundOnline q Salt Party G setup.shamir.threshold)
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedPvssDecSoundExp setup pk β) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (q : ℝ) := by
  unfold saltedPvssDecSoundExp
  refine (bfrom_salted_uniqueBad_le O B hB
    (fun (decShare, π) => Sum.inr ⟨pk, β • pk, decShare, π.commit⟩)
    (fun (decShare, π) c => decide
      (PVSS.decryptCheck (Function.Embedding.refl (ZMod q)) setup pk (β • pk) decShare
        ⟨π.commit, c, π.response⟩ = true ∧ decShare ≠ β • setup.h))
    (decBadPred setup pk β)
    (fun ⟨decShare, π⟩ c hw => by
      simp only [decide_eq_true_eq] at hw
      simp only [decBadPred, decide_eq_true_eq]
      exact ⟨trivial, trivial, hw.2, π.response, hw.1⟩)
    (decBadPred_unique setup hpk β)).trans_eq (by simp only [ZMod.card])

end ConcreteBFROM

/-! ### Concrete `(S, T)`-`AI-ROM` and Pure-ROM (`S = 0`) Soundness Bounds -/

section ConcreteAIROM

variable {q : ℕ} [Fact q.Prime] {Salt Party G : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]

/-- **AI-ROM Malicious-Dealer Soundness Bound.** Unconditional `(S, T)`-`AI-ROM` bound for any
`1 <= P` and `0 < slack`. -/
public theorem airom_saltedPvssDealSound_le {S T P : ℕ} (setup : PVSS.Setup q Party G)
    (hg : setup.g ≠ 0) (pk : Party → G) {s : Finset Party}
    (hs : Shamir.authorized setup.shamir s)
    (A : SaltedPVSSDealSoundAdversary (Salt := Salt) setup S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedPvssDealSoundGame setup pk s A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (q : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedPvssDealSoundExp setup pk s)
    (fun _ hB => isQueryBounded_saltedPvssDealSoundExp setup pk s hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedPvssDealSound_le setup hg pk hs O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Malicious-Dealer Soundness Bound (factor-2 regime).** Specializes
`airom_saltedPvssDealSound_le` to `(S + slack) * (T + 1) <= P`. -/
public theorem airom_saltedPvssDealSound_le_two {S T P : ℕ} (setup : PVSS.Setup q Party G)
    (hg : setup.g ≠ 0) (pk : Party → G) {s : Finset Party}
    (hs : Shamir.authorized setup.shamir s)
    (A : SaltedPVSSDealSoundAdversary (Salt := Salt) setup S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedPvssDealSoundGame setup pk s A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (q : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (saltedPvssDealSoundExp setup pk s)
    (fun _ hB => isQueryBounded_saltedPvssDealSoundExp setup pk s hB) A hA hslack hregime
    fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedPvssDealSound_le setup hg pk hs O (A.online σ) (hA.online_bounded σ)

/-- **Pure-ROM (`S = 0`) Malicious-Dealer Soundness Corollary.** Junk-free bound `(T + 1) / q`
with no presampling budget `P` or failure `slack`. -/
public theorem airom_saltedPvssDealSound_zero_le {T : ℕ} (setup : PVSS.Setup q Party G)
    (hg : setup.g ≠ 0) (pk : Party → G) {s : Finset Party}
    (hs : Shamir.authorized setup.shamir s)
    (A : SaltedPVSSDealSoundAdversary (Salt := Salt) setup 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedPvssDealSoundGame setup pk s A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (q : ℝ) := by
  rw [saltedPvssDealSoundGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedPvssDealSound_le (P := 0) setup hg pk hs ⟨∅, le_rfl, fun _ => 0⟩
      (A.online Fin.elim0) (hA.online_bounded Fin.elim0)

/-- **AI-ROM Malicious-Decryptor Soundness Bound.** Unconditional `(S, T)`-`AI-ROM` bound for any
`1 <= P` and `0 < slack`. -/
public theorem airom_saltedPvssDecSound_le {S T P : ℕ} (setup : PVSS.Setup q Party G)
    {pk : G} (hpk : pk ≠ 0) (β : ZMod q)
    (A : SaltedPVSSDecSoundAdversary q Salt Party G setup.shamir.threshold S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedPvssDecSoundGame setup pk β A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (q : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedPvssDecSoundExp setup pk β)
    (fun _ hB => isQueryBounded_saltedPvssDecSoundExp setup pk β hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedPvssDecSound_le setup hpk β O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Malicious-Decryptor Soundness Bound (factor-2 regime).** Specializes
`airom_saltedPvssDecSound_le` to `(S + slack) * (T + 1) <= P`. -/
public theorem airom_saltedPvssDecSound_le_two {S T P : ℕ} (setup : PVSS.Setup q Party G)
    {pk : G} (hpk : pk ≠ 0) (β : ZMod q)
    (A : SaltedPVSSDecSoundAdversary q Salt Party G setup.shamir.threshold S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedPvssDecSoundGame setup pk β A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (q : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (saltedPvssDecSoundExp setup pk β)
    (fun _ hB => isQueryBounded_saltedPvssDecSoundExp setup pk β hB) A hA hslack hregime
    fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedPvssDecSound_le setup hpk β O (A.online σ) (hA.online_bounded σ)

/-- **Pure-ROM (`S = 0`) Malicious-Decryptor Soundness Corollary.** Junk-free bound `(T + 1) / q`
with no presampling budget `P` or failure `slack`. -/
public theorem airom_saltedPvssDecSound_zero_le {T : ℕ} (setup : PVSS.Setup q Party G)
    {pk : G} (hpk : pk ≠ 0) (β : ZMod q)
    (A : SaltedPVSSDecSoundAdversary q Salt Party G setup.shamir.threshold 0)
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedPvssDecSoundGame setup pk β A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (q : ℝ) := by
  rw [saltedPvssDecSoundGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedPvssDecSound_le (P := 0) setup hpk β ⟨∅, le_rfl, fun _ => 0⟩
      (A.online Fin.elim0) (hA.online_bounded Fin.elim0)

end ConcreteAIROM

/-! ### Sharp Unconditional Asymptotic `Negligible` Soundness Lifts -/

section Asymptotic

private theorem negligible_of_pvss_sound_bound {Salt : ℕ → Type} [∀ n, Fintype (Salt n)]
    {q S T : ℕ → ℕ} {g : ℕ → Game} (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hq : Negligible (fun n => (1 : ℝ≥0) / (q n : ℝ≥0)))
    (hbd0 : ∀ᶠ n in Filter.atTop, S n = 0 →
      (Game.succProbability (g n) : ℝ) ≤ ((T n + 1 : ℕ) : ℝ) / (q n : ℝ))
    (hbd : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((((S n + (n + 1)) * (T n + 1) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) +
          ((T n + 1 : ℕ) : ℝ) / (q n : ℝ)) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible (fun n => Game.succProbability (g n)) := by
  let polyQ : ℕ → ℕ := fun n => T n + 1
  have hpolyQ : PolynomiallyBounded polyQ := hT.add (.const 1)
  let polyD : ℕ → ℕ := fun n => (n + 2) * polyQ n
  have hpolyD : PolynomiallyBounded polyD := (PolynomiallyBounded.id.add (.const 2)).mul hpolyQ
  let saltTerm : ℕ → ℝ≥0 := fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)
  let qTerm : ℕ → ℝ≥0 := fun n => (1 : ℝ≥0) / (q n : ℝ≥0)
  have hsalt_neg : Negligible saltTerm := hSaltS
  have hq_neg : Negligible qTerm := hq
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((polyD n : ℝ) * (saltTerm n : ℝ) + (polyQ n : ℝ) * (qTerm n : ℝ)) +
          ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hbd0, hbd] with n hb0 hb
    have hq_eq : ((T n + 1 : ℕ) : ℝ) / (q n : ℝ) = (polyQ n : ℝ) * (qTerm n : ℝ) := by
      simp only [polyQ, qTerm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
      ring
    by_cases hS0 : S n = 0
    · have h0 := hb0 hS0
      rw [hq_eq] at h0
      have hnn1 : 0 ≤ (polyD n : ℝ) * (saltTerm n : ℝ) := by positivity
      have hnn2 : 0 ≤ (polyQ n : ℝ) * (qTerm n : ℝ) := by positivity
      linarith [inv_nonneg.mpr (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (n + 1))]
    · have hS1 : 1 ≤ S n := Nat.pos_of_ne_zero hS0
      have hlin : (S n + (n + 1) : ℕ) ≤ (n + 2) * S n := by nlinarith
      have hPsplit : (((S n + (n + 1)) * (T n + 1) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
          (polyD n : ℝ) * (saltTerm n : ℝ) := by
        calc (((S n + (n + 1)) * (T n + 1) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)
            ≤ (((n + 2) * S n * (T n + 1) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
              gcongr
          _ = (polyD n : ℝ) * (saltTerm n : ℝ) := by
              simp only [polyD, polyQ, saltTerm, NNReal.coe_div, NNReal.coe_natCast]
              push_cast
              ring
      rw [hq_eq, Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
      linarith
  negligible eventually hle

variable {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
  {Salt Party G : ℕ → Type}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Party n)] [∀ n, DecidableEq (Party n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
  [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]

/-- **Asymptotic Unconditional `AI-ROM` Malicious-Dealer Soundness.** Requires only polynomially
bounded `T`, negligible `S n / |Salt n|`, and negligible `1 / q n`. -/
public theorem negligible_airom_saltedPvssDealSound {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hq : Negligible (fun n => (1 : ℝ≥0) / (q n : ℝ≥0)))
    (setup : ∀ n, PVSS.Setup (q n) (Party n) (G n)) (hg : ∀ᶠ n in Filter.atTop, (setup n).g ≠ 0)
    (pk : ∀ n, Party n → G n) (s : ∀ n, Finset (Party n))
    (hs : ∀ᶠ n in Filter.atTop, Shamir.authorized (setup n).shamir (s n))
    (A : ∀ n, SaltedPVSSDealSoundAdversary (Salt := Salt n) (setup n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability
      (saltedPvssDealSoundGame (setup n) (pk n) (s n) (A n))) := by
  refine negligible_of_pvss_sound_bound hT hSaltS hq ?_ ?_
  · filter_upwards [hg, hs, hA] with n hgn hsn hAn hS0
    have h0 : ∀ (k : ℕ) (hk : k = 0) (Ak : SaltedPVSSDealSoundAdversary (Salt := Salt n)
        (setup n) k), Ak.IsQueryBounded (T n) →
        (Game.succProbability (saltedPvssDealSoundGame (setup n) (pk n) (s n) Ak) : ℝ) ≤
          ((T n + 1 : ℕ) : ℝ) / (q n : ℝ) := fun k hk Ak hAk => by
      subst hk
      exact airom_saltedPvssDealSound_zero_le (setup n) hgn (pk n) hsn Ak hAk
    exact h0 (S n) hS0 (A n) hAn
  · filter_upwards [hg, hs, hA] with n hgn hsn hAn
    refine airom_saltedPvssDealSound_le_two (P := (S n + (n + 1)) * (T n + 1))
      (setup n) hgn (pk n) hsn (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) ?_
    push_cast
    linarith

/-- **Asymptotic Unconditional `AI-ROM` Malicious-Decryptor Soundness.** Requires only polynomially
bounded `T`, negligible `S n / |Salt n|`, and negligible `1 / q n`. -/
public theorem negligible_airom_saltedPvssDecSound {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hq : Negligible (fun n => (1 : ℝ≥0) / (q n : ℝ≥0)))
    (setup : ∀ n, PVSS.Setup (q n) (Party n) (G n))
    (pk : ∀ n, G n) (hpk : ∀ᶠ n in Filter.atTop, pk n ≠ 0) (β : ∀ n, ZMod (q n))
    (A : ∀ n, SaltedPVSSDecSoundAdversary (q n) (Salt n) (Party n) (G n)
      (setup n).shamir.threshold (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability
      (saltedPvssDecSoundGame (setup n) (pk n) (β n) (A n))) := by
  refine negligible_of_pvss_sound_bound hT hSaltS hq ?_ ?_
  · filter_upwards [hpk, hA] with n hpkn hAn hS0
    have h0 : ∀ (k : ℕ) (hk : k = 0) (Ak : SaltedPVSSDecSoundAdversary (q n) (Salt n) (Party n)
        (G n) (setup n).shamir.threshold k), Ak.IsQueryBounded (T n) →
        (Game.succProbability (saltedPvssDecSoundGame (setup n) (pk n) (β n) Ak) : ℝ) ≤
          ((T n + 1 : ℕ) : ℝ) / (q n : ℝ) := fun k hk Ak hAk => by
      subst hk
      exact airom_saltedPvssDecSound_zero_le (setup n) hpkn (β n) Ak hAk
    exact h0 (S n) hS0 (A n) hAn
  · filter_upwards [hpk, hA] with n hpkn hAn
    refine airom_saltedPvssDecSound_le_two (P := (S n + (n + 1)) * (T n + 1))
      (setup n) hpkn (β n) (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) ?_
    push_cast
    linarith

end Asymptotic

/-! ### Closed `T = 1` Non-Vacuity Witnesses -/

/-- Closed `T = 1` concrete `AI-ROM` soundness witnesses on 2-out-of-3 `ZMod 257`
(`S = 4`, `T = 1`, `P = 16`, `slack = 4`, `Salt = BitString 12`, proving `< 1 / 8`). Both online
adversaries genuinely execute 1 oracle query (and fail `IsQueryBounded 0`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let shamir := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 257) (by decide) (by decide)
    let setup : PVSS.Setup 257 (Fin 3) (ZMod 257) := ⟨shamir, 1, 1⟩
    let d0 : PVSS.Dealing setup := ⟨fun _ => 0, fun _ => 0⟩
    let A : SaltedPVSSDealSoundAdversary (Salt := BitString 12) setup 4 :=
      { preprocess := fun _ _ => false
        online := fun _ a =>
          ProbOracleComp.query (dealOracleInput a (fun _ => 1) d0 (fun _ => (0, 0))) >>=
            fun _ => pure (d0, ⟨fun _ => (0, 0), fun _ => 0⟩) }
    let B : SaltedPVSSDecSoundAdversary 257 (BitString 12) (Fin 3) (ZMod 257)
        setup.shamir.threshold 4 :=
      { preprocess := fun _ _ => false
        online := fun _ a =>
          ProbOracleComp.query (decOracleInput setup.shamir.threshold a 1 1 0 (0, 0)) >>=
            fun _ => pure (0, ⟨(0, 0), 0⟩) }
    ¬ A.IsQueryBounded 0 ∧ ¬ B.IsQueryBounded 0 ∧
      (Game.succProbability (saltedPvssDealSoundGame setup (fun _ => 1) Finset.univ A) : ℝ) <
        1 / 8 ∧
      (Game.succProbability (saltedPvssDecSoundGame setup (1 : ZMod 257) 1 B) : ℝ) < 1 / 8 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro shamir setup d0 A B
  have hs : Shamir.authorized setup.shamir (Finset.univ : Finset (Fin 3)) := by
    simp [Shamir.authorized, setup, shamir, Shamir.zmodShamirParams]
  have h1 := airom_saltedPvssDealSound_le_two (S := 4) (T := 1) (P := 16) (slack := 4)
    setup one_ne_zero (fun _ => 1) hs A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0)
    (by norm_num) (by norm_num)
  have h2 := airom_saltedPvssDecSound_le_two (S := 4) (T := 1) (P := 16) (slack := 4)
    setup (pk := (1 : ZMod 257)) one_ne_zero 1 B
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0)
    (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, h2pow] at h1 h2
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · intro h
    have h0 := h.online_bounded (fun _ => false) (fun _ => false)
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h0).1
    simp at h1
  · intro h
    have h0 := h.online_bounded (fun _ => false) (fun _ => false)
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h0).1
    simp at h1

end Cslib.Crypto.AIROM.SaltedPVSS
