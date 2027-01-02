/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Games
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Game.Linear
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

Both bounds follow from a single cylinder-acceptance induction (`cylinderAcc_badHit_le`) over
any unique-bad-challenge predicate on an unfixed salt slice, combined with special soundness of
Chaum-Pedersen DLEQ (`PVSS.extract_poly_of_dleq` and `PVSS.decShare_eq_of_dleq`).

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

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal Probability

/-! ### Generic Unique-Bad-Challenge Cylinder Engine -/

section UniqueBadEngine

private theorem cylinderAcc_mono_prog {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    {p₁ p₂ : ProbOracleComp (fun _ : D => R) Bool}
    (h : ∀ H : D → R, Pr[p₁.run fun x => pure (H x)] ≤ Pr[p₂.run fun x => pure (H x)]) :
    cylinderAcc μ J z p₁ ≤ cylinderAcc μ J z p₂ := by
  refine Finset.sum_le_sum fun H _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (h H) ENNReal.toReal_nonneg
  · exact le_rfl

private theorem cylinderAcc_badHit_le {D R α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    {P : ℕ} (O : BitFixingOracle D R P)
    (bad : D → R → Bool) (huniq : ∀ q r₁ r₂, bad q r₁ = true → bad q r₂ = true → r₁ = r₂)
    (target : α → D) (htarget : ∀ out, target out ∉ O.fixed) :
    ∀ {k : ℕ} {p : ProbOracleComp (fun _ : D => R) α}, p.IsQueryBounded k →
      ∀ (J : Finset D) (z : D → R), Disjoint J O.fixed → (∀ q ∈ J, bad q (z q) = false) →
        cylinderAcc O.toPMF J z
          (p >>= fun out => ProbOracleComp.query (target out) >>= fun c =>
            pure (bad (target out) c)) ≤
          (((k + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  intro k p hp
  induction hp with
  | pure a k =>
    intro J z hJI hinv
    simp only [pure_bind]
    change cylinderAcc _ _ _ (OracleComp.query (Sum.inr (target a)) >>= _) ≤ _
    by_cases hm : target a ∈ J
    · rw [cylinderAcc_query_inr_mem _ z hm, hinv (target a) hm, cylinderAcc_pure_false]
      positivity
    · rw [show (OracleComp.query (Sum.inr (target a)) >>= fun c =>
          (pure (bad (target a) c) : ProbOracleComp (fun _ : D => R) Bool)) =
          (OracleComp.query (Sum.inr (target a)) >>= fun r => @ite _ (bad (target a) r = true)
            (Classical.propDecidable _) (pure true) (pure false)) from
        congrArg _ (funext fun r => by cases bad (target a) r <;> simp)]
      have hle : ((0 + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      exact (cylinderAcc_query_inr_hit_le O (n := 0) (z := z) hJI (htarget a) hm
        (fun r => bad (target a) r = true) (huniq (target a))
        (fun _ => pure false) fun _ _ => by simp [cylinderAcc_pure_false]).trans (by gcongr)
  | liftBind q cont rem _ ih =>
    intro J z hJI hinv
    cases q with
    | inl m =>
      change cylinderAcc _ _ _ (OracleComp.query (Sum.inl m) >>= fun r => _) ≤ _
      exact cylinderAcc_query_inl_le _ J z m _ fun i => ih i J z hJI hinv
    | inr x =>
      change cylinderAcc _ _ _ (OracleComp.query (Sum.inr x) >>= fun r => _) ≤ _
      simp only [Sum.elim_inr]
      have hle : ((rem + 1 : ℕ) : ℝ) ≤ ((rem + 1 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      by_cases hm : x ∈ J
      · rw [cylinderAcc_query_inr_mem _ z hm]
        exact (ih (z x) J z hJI hinv).trans (by gcongr)
      · by_cases hfix : x ∈ O.fixed
        · rw [cylinderAcc_query_inr_fixed O.toPMF J z
            (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hfix]
          exact (ih (O.vals x) J z hJI hinv).trans (by gcongr)
        · refine (cylinderAcc_mono_prog O.toPMF J z fun H => ?_).trans <|
            cylinderAcc_query_inr_hit_le O (n := rem + 1) (z := z) hJI hfix hm
              (fun r => bad x r = true) (huniq x)
              (fun r => cont r >>= fun out => ProbOracleComp.query (target out) >>= fun c =>
                pure (bad (target out) c)) fun r hr => ?_
          · rw [prob_run_query_inr, prob_run_query_inr]
            split_ifs
            · simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply_self, ENNReal.toReal_one]
              exact Probability.PMF.toReal_apply_le_one _ _
            · exact le_rfl
          · rw [← Finset.card_insert_of_notMem hm]
            refine ih r (insert x J) (Function.update z x r)
              (Finset.disjoint_insert_left.mpr ⟨hfix, hJI⟩) fun y hy => ?_
            rcases Finset.mem_insert.mp hy with rfl | hyJ
            · simpa only [Function.update_self] using Bool.eq_false_iff.mpr hr
            · rw [Function.update_of_ne (show y ≠ x from fun h => hm (h ▸ hyJ))]
              exact hinv y hyJ

private theorem bfrom_salted_uniqueBad_le {Salt X R α : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P T : ℕ} (O : BitFixingOracle (Salt × X) R P)
    (B : Salt → ProbOracleComp (fun _ : Salt × X => R) α)
    (hB : ∀ a, (B a).IsQueryBounded T)
    (target : α → X) (win : α → R → Bool) (bad : X → R → Bool)
    (hwin : ∀ out c, win out c = true → bad (target out) c = true)
    (huniq : ∀ x r₁ r₂, bad x r₁ = true → bad x r₂ = true → r₁ = r₂) :
    (Game.succProbability (bfromGame O (fun B' => do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let out ← B' a
      let c ← ProbOracleComp.query (a, target out)
      pure (win out c)) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  classical
  have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  let z₀ : Salt × X → R := fun _ => Classical.arbitrary R
  rw [Game.coe_succProbability, bfromGame_eq, ← cylinderAcc_empty O.toPMF z₀,
    cylinderAcc_sample_unif_eq, ← div_eq_inv_mul]
  have hterm (a : Salt) :
      cylinderAcc O.toPMF ∅ z₀ (B a >>= fun out => ProbOracleComp.query (a, target out) >>=
          fun c => pure (win out c)) ≤
        (if a ∈ O.fixed.image Prod.fst then (1 : ℝ) else 0) +
          ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    by_cases ha : a ∈ O.fixed.image Prod.fst
    · simp only [ha, ↓reduceIte]
      exact ((cylinderAcc_le_cylinder O.toPMF ∅ z₀ _).trans_eq
        (by simpa using O.toPMF_cylinder_toReal (Finset.disjoint_empty_left O.fixed) z₀)).trans
        (le_add_of_nonneg_right (by positivity))
    · simp only [ha, ↓reduceIte, zero_add]
      refine (cylinderAcc_mono_prog O.toPMF ∅ z₀ fun H => ?_).trans <|
        (cylinderAcc_badHit_le O (fun (_, x) c => bad x c) (fun (_, x) => huniq x)
          (fun out => (a, target out)) (fun out hx => ha (Finset.mem_image.mpr ⟨_, hx, rfl⟩))
          (hB a) ∅ z₀ (Finset.disjoint_empty_left _) (fun _ h => absurd h (Finset.notMem_empty _))
        ).trans_eq (by simp)
      simp only [run_bind, run_query, run_pure, ProbComp.eval_bind, ProbComp.eval_pure, pure_bind]
      rw [← Game.coe_succProbability, ← Game.coe_succProbability]
      refine NNReal.coe_le_coe.mpr (Game.succProbability_bind_mono_on_support _ fun out _ => ?_)
      by_cases hw : win out (H (a, target out)) = true
      · simp [hw, hwin out _ hw]
      · simp [Bool.eq_false_iff.mpr hw, Game.succProbability]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hterm a) hSalt_pos.le).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hSalt_pos.ne', Finset.sum_boole]
  refine add_le_add (div_le_div_of_nonneg_right ?_ hSalt_pos.le) le_rfl
  exact_mod_cast (Finset.card_le_card (s := Finset.univ.filter (· ∈ O.fixed.image Prod.fst))
    (t := O.fixed.image Prod.fst) fun _ ha => (Finset.mem_filter.mp ha).2).trans
    (Finset.card_image_le.trans O.card_le)

private theorem bfrom_salted_zmod_uniqueBad_le {q P T : ℕ} [Fact q.Prime] {Salt X α : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X]
    (O : BitFixingOracle (Salt × X) (ZMod q) P)
    (B : Salt → ProbOracleComp (fun _ : Salt × X => ZMod q) α)
    (hB : ∀ a, (B a).IsQueryBounded T)
    (target : α → X) (win : α → ZMod q → Bool) (bad : X → ZMod q → Bool)
    (hwin : ∀ out c, win out c = true → bad (target out) c = true)
    (huniq : ∀ x c₁ c₂, bad x c₁ = true → bad x c₂ = true → c₁ = c₂) :
    (Game.succProbability (bfromGame O (fun B' => do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let out ← B' a
      let c ← ProbOracleComp.query (a, target out)
      pure (win out c)) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (q : ℝ) := by
  simpa only [ZMod.card] using bfrom_salted_uniqueBad_le O B hB target win bad hwin huniq

end UniqueBadEngine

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
    by_contra hne
    let : NeZero q := ⟨Nat.Prime.ne_zero Fact.out⟩
    choose z₁ hz₁ using fun i : s => h₁.2.2 i.val i.property
    choose z₂ hz₂ using fun i : s => h₂.2.2 i.val i.property
    let d : PVSS.Dealing setup := ⟨inp.commit, inp.encShare⟩
    obtain ⟨a, ha, henc⟩ := PVSS.extract_poly_of_dleq (Function.Embedding.refl (ZMod q))
      setup pk d hs (fun i => ⟨inp.proofCommit i.val, c₁, z₁ i, c₂, z₂ i, hne⟩) fun i =>
        ⟨(PVSS.dealCheck_eq_accepts _ setup pk d i.val _).mp (hz₁ i),
         (PVSS.dealCheck_eq_accepts _ setup pk d i.val _).mp (hz₂ i)⟩
    exact h₁.2.1 ⟨a, ha, henc hg⟩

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
  refine bfrom_salted_zmod_uniqueBad_le O B hB
    (fun out => Sum.inl ⟨pk, out.fst.commit, out.fst.encShare, out.snd.commit⟩)
    (saltedPvssDealSoundWin setup pk s) (dealBadPred setup pk s)
    (fun ⟨d, π⟩ c hw => by
      simp only [saltedPvssDealSoundWin, decide_eq_true_eq] at hw
      simp only [dealBadPred, decide_eq_true_eq]
      exact ⟨trivial, hw.2, fun i hi => ⟨π.response i, hw.1 i hi⟩⟩)
    (dealBadPred_unique setup hg pk hs)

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
    by_contra hne
    let : NeZero q := ⟨Nat.Prime.ne_zero Fact.out⟩
    obtain ⟨z₁, hz₁⟩ := h₁.2.2.2
    obtain ⟨z₂, hz₂⟩ := h₂.2.2.2
    exact h₁.2.2.1 <| PVSS.decShare_eq_of_dleq (Function.Embedding.refl (ZMod q)) setup hpk β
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
  refine bfrom_salted_zmod_uniqueBad_le O B hB
    (fun (decShare, π) => Sum.inr ⟨pk, β • pk, decShare, π.commit⟩)
    (fun (decShare, π) c => decide
      (PVSS.decryptCheck (Function.Embedding.refl (ZMod q)) setup pk (β • pk) decShare
        ⟨π.commit, c, π.response⟩ = true ∧ decShare ≠ β • setup.h))
    (decBadPred setup pk β)
    (fun ⟨decShare, π⟩ c hw => by
      simp only [decide_eq_true_eq] at hw
      simp only [decBadPred, decide_eq_true_eq]
      exact ⟨trivial, trivial, hw.2, π.response, hw.1⟩)
    (decBadPred_unique setup hpk β)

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
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hq : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n)
    (hbd : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((((S n + (n + 1)) * (T n + 1) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) +
          ((T n + 1 : ℕ) : ℝ) / (q n : ℝ)) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible (fun n => Game.succProbability (g n)) := by
  let polyQ : ℕ → ℕ := fun n => T n + 1
  have hpolyQ : PolynomiallyBounded polyQ := hT.add (.const 1)
  let polyD : ℕ → ℕ := fun n => (n + 2) * polyQ n
  have hpolyD : PolynomiallyBounded polyD := (PolynomiallyBounded.id.add (.const 2)).mul hpolyQ
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((polyQ n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (polyD n : ℝ) / (2 : ℝ) ^ n) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hSalt, hq, hbd] with n hSaltn hqn hb
    have hS' : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) := by exact_mod_cast hSaltn
    have hq' : (2 : ℝ) ^ n ≤ (q n : ℝ) := by exact_mod_cast hqn
    have hPsplit : (((S n + (n + 1)) * (T n + 1) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
        (polyQ n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (((n + 1) * polyQ n : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      rw [show (((S n + (n + 1)) * (T n + 1) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) =
          (polyQ n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
            (((n + 1) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) by
        simp only [polyQ]
        push_cast
        ring]
      gcongr
    have hqsplit : ((T n + 1 : ℕ) : ℝ) / (q n : ℝ) ≤ (polyQ n : ℝ) / (2 : ℝ) ^ n := by
      simpa only [polyQ] using
        div_le_div_of_nonneg_left (Nat.cast_nonneg (T n + 1)) (by positivity) hq'
    have hD : (((n + 1) * polyQ n : ℕ) : ℝ) / (2 : ℝ) ^ n + (polyQ n : ℝ) / (2 : ℝ) ^ n =
        (polyD n : ℝ) / (2 : ℝ) ^ n := by
      simp only [polyD, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    linarith
  negligible eventually hle

variable {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
  {Salt Party G : ℕ → Type}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Party n)] [∀ n, DecidableEq (Party n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
  [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]

/-- **Asymptotic Unconditional `AI-ROM` Malicious-Dealer Soundness.** Requires only polynomially
bounded `T`, negligible `S n / |Salt n|`, eventually `2 ^ n <= |Salt n|`, and eventually
`2 ^ n <= q n`. -/
public theorem negligible_airom_saltedPvssDealSound {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hq : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n)
    (setup : ∀ n, PVSS.Setup (q n) (Party n) (G n)) (hg : ∀ᶠ n in Filter.atTop, (setup n).g ≠ 0)
    (pk : ∀ n, Party n → G n) (s : ∀ n, Finset (Party n))
    (hs : ∀ᶠ n in Filter.atTop, Shamir.authorized (setup n).shamir (s n))
    (A : ∀ n, SaltedPVSSDealSoundAdversary (Salt := Salt n) (setup n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability
      (saltedPvssDealSoundGame (setup n) (pk n) (s n) (A n))) := by
  refine negligible_of_pvss_sound_bound hT hSaltS hSalt hq ?_
  filter_upwards [hg, hs, hA] with n hgn hsn hAn
  refine airom_saltedPvssDealSound_le_two (P := (S n + (n + 1)) * (T n + 1))
    (setup n) hgn (pk n) hsn (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) ?_
  push_cast
  linarith

/-- **Asymptotic Unconditional `AI-ROM` Malicious-Decryptor Soundness.** Requires only polynomially
bounded `T`, negligible `S n / |Salt n|`, eventually `2 ^ n <= |Salt n|`, and eventually
`2 ^ n <= q n`. -/
public theorem negligible_airom_saltedPvssDecSound {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hq : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n)
    (setup : ∀ n, PVSS.Setup (q n) (Party n) (G n))
    (pk : ∀ n, G n) (hpk : ∀ᶠ n in Filter.atTop, pk n ≠ 0) (β : ∀ n, ZMod (q n))
    (A : ∀ n, SaltedPVSSDecSoundAdversary (q n) (Salt n) (Party n) (G n)
      (setup n).shamir.threshold (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability
      (saltedPvssDecSoundGame (setup n) (pk n) (β n) (A n))) := by
  refine negligible_of_pvss_sound_bound hT hSaltS hSalt hq ?_
  filter_upwards [hpk, hA] with n hpkn hAn
  refine airom_saltedPvssDecSound_le_two (P := (S n + (n + 1)) * (T n + 1))
    (setup n) hpkn (β n) (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) ?_
  push_cast
  linarith

end Asymptotic

/-! ### Closed `T = 1` Non-Vacuity Witnesses -/

/-- Closed `T = 1` concrete `AI-ROM` soundness witnesses on 2-out-of-3 `ZMod 257`
(`S = 4`, `T = 1`, `P = 16`, `slack = 4`, `Salt = BitString 12`, proving `< 1 / 8`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let shamir := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 257) (by decide) (by decide)
    let setup : PVSS.Setup 257 (Fin 3) (ZMod 257) := ⟨shamir, 1, 1⟩
    let A : SaltedPVSSDealSoundAdversary (Salt := BitString 12) setup 4 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (⟨fun _ => 0, fun _ => 0⟩, ⟨fun _ => (0, 0), fun _ => 0⟩) }
    let B : SaltedPVSSDecSoundAdversary 257 (BitString 12) (Fin 3) (ZMod 257)
        setup.shamir.threshold 4 :=
      { preprocess := fun _ _ => false, online := fun _ _ => pure (0, ⟨(0, 0), 0⟩) }
    (Game.succProbability (saltedPvssDealSoundGame setup (fun _ => 1) Finset.univ A) : ℝ) < 1 / 8 ∧
      (Game.succProbability (saltedPvssDecSoundGame setup (1 : ZMod 257) 1 B) : ℝ) < 1 / 8 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro shamir setup A B
  have hs : Shamir.authorized setup.shamir (Finset.univ : Finset (Fin 3)) := by
    simp [Shamir.authorized, setup, shamir, Shamir.zmodShamirParams]
  have h1 := airom_saltedPvssDealSound_le_two (S := 4) (T := 1) (P := 16) (slack := 4)
    setup one_ne_zero (fun _ => 1) hs A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) (by norm_num) (by norm_num)
  have h2 := airom_saltedPvssDecSound_le_two (S := 4) (T := 1) (P := 16) (slack := 4)
    setup (pk := (1 : ZMod 257)) one_ne_zero 1 B
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, h2pow] at h1 h2
  exact ⟨by linarith, by linarith⟩

end Cslib.Crypto.AIROM.SaltedPVSS
