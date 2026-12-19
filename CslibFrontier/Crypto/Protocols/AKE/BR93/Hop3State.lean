/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.DDH
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# BR93 Hop 3 state invariants and monotonicity

Internal state-monotonicity, reachability-invariant, and relational dead-state coupling lemmas
supporting the DDH hybrid step in `CslibFrontier.Crypto.Protocols.AKE.BR93.Hop3Couple` and
`CslibFrontier.Crypto.Protocols.AKE.BR93`.

## Main definitions

* `Cslib.Crypto.Protocols.AKE.simPreChallenger`: BR93 challenger variant allowing presampled
  exponent distributions at indices `iStar` and `jStar` and challenge key distribution `dC`.
* `Cslib.Crypto.Protocols.AKE.ddhAuthInv`: authentication reachability invariant shared by
  `simPreChallenger` and `ddhSimHandler`.
* `Cslib.Crypto.Protocols.AKE.br93AuthInv`: extended reachability invariant recording the embedded
  `uWord`/`vWord` shares and tested-slot freshness for `simPreChallenger`.

## Main results

* `Cslib.Crypto.Protocols.AKE.runWith_map_eq_of_rel_dead`: relational coupling for `runWith` with
  monotone dead-state predicates.
* `Cslib.Crypto.Protocols.AKE.isTargetPair_eq_of_mono`: stability of `isTargetPair` under monotone
  state transitions.
* `Cslib.Crypto.Protocols.AKE.simPreChallenger_step_mono`,
  `Cslib.Crypto.Protocols.AKE.ddhSimHandler_step_mono`: structural monotonicity of both
  challengers.
* `Cslib.Crypto.Protocols.AKE.simPreChallenger_ddhAuthInv_pres`,
  `Cslib.Crypto.Protocols.AKE.br93AuthInv_pres_pre`,
  `Cslib.Crypto.Protocols.AKE.ddhAuthInv_pres`: invariant preservation lemmas.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Relational dead-state coupling and list-lookup helpers -/

/-- Direct relational coupling for `runWith` with monotone dead-state predicates: if `rel`
implies `post₁ = post₂`, `dead₁`/`dead₂` are monotone and force `post₁ = false`/`post₂ = false`,
and every `rel`-related query either couples onto `rel ∨ (dead₁ ∧ dead₂)` or lands unconditionally
in `dead₁`/`dead₂`, then the post-processed output distributions are identical. -/
theorem runWith_map_eq_of_rel_dead {Query S₁ S₂ : Type} {spec : Query → Type}
    (h₁ : (q : Query) → StateT S₁ PMF (spec q)) (h₂ : (q : Query) → StateT S₂ PMF (spec q))
    (rel : S₁ → S₂ → Prop) (dead₁ : S₁ → Prop) (dead₂ : S₂ → Prop)
    (post₁ : Bool × S₁ → Bool) (post₂ : Bool × S₂ → Bool)
    (hpost : ∀ b s₁ s₂, rel s₁ s₂ → post₁ (b, s₁) = post₂ (b, s₂))
    (hdead₁_post : ∀ b s₁, dead₁ s₁ → post₁ (b, s₁) = false)
    (hdead₂_post : ∀ b s₂, dead₂ s₂ → post₂ (b, s₂) = false)
    (hdead₁_mono : ∀ q s₁, dead₁ s₁ → ∀ a s₁', (a, s₁') ∈ (h₁ q s₁).support → dead₁ s₁')
    (hdead₂_mono : ∀ q s₂, dead₂ s₂ → ∀ a s₂', (a, s₂') ∈ (h₂ q s₂).support → dead₂ s₂')
    (hstep : ∀ q s₁ s₂, rel s₁ s₂ →
      (∃ μ : PMF (spec q × S₁ × S₂),
        μ.map (fun (a, s₁', _) => (a, s₁')) = h₁ q s₁ ∧
        μ.map (fun (a, _, s₂') => (a, s₂')) = h₂ q s₂ ∧
        ∀ a s₁' s₂', (a, s₁', s₂') ∈ μ.support →
          rel s₁' s₂' ∨ (dead₁ s₁' ∧ dead₂ s₂')) ∨
      ((∀ a s₁', (a, s₁') ∈ (h₁ q s₁).support → dead₁ s₁') ∧
       (∀ a s₂', (a, s₂') ∈ (h₂ q s₂).support → dead₂ s₂')))
    (prog : ProbOracleComp spec Bool) (s₁ : S₁) (s₂ : S₂) (hrel : rel s₁ s₂) :
    (ProbOracleComp.runWith h₁ prog s₁).map post₁ =
      (ProbOracleComp.runWith h₂ prog s₂).map post₂ := by
  have hkill {S : Type} (h : (q : Query) → StateT S PMF (spec q))
      (dead : S → Prop) (post : Bool × S → Bool)
      (hdp : ∀ b s, dead s → post (b, s) = false)
      (hdm : ∀ q s, dead s → ∀ a s', (a, s') ∈ (h q s).support → dead s')
      (p : ProbOracleComp spec Bool) (t : S) (ht : dead t) :
      (ProbOracleComp.runWith h p t).map post = PMF.pure false := by
    refine PMF.ext fun b => ?_
    have hsupp : ∀ x ∈ (ProbOracleComp.runWith h p t).support, post x = false := by
      intro x hx
      exact hdp x.1 x.2 (ProbOracleComp.runWith_invariant h dead hdm p t ht x.1 x.2 hx)
    rw [PMF.map_apply]
    cases b with
    | true =>
      simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
      exact tsum_eq_zero_iff.mpr fun x => by
        by_cases hx : (ProbOracleComp.runWith h p t) x = 0
        · simp [hx]
        · have := hsupp x ((PMF.mem_support_iff _ _).mpr hx); simp [this]
    | false =>
      simp only [PMF.pure_apply, ↓reduceIte]
      trans ∑' x, (ProbOracleComp.runWith h p t) x
      · exact tsum_congr fun x => by
          by_cases hx : (ProbOracleComp.runWith h p t) x = 0
          · simp [hx]
          · have := hsupp x ((PMF.mem_support_iff _ _).mpr hx); simp [this]
      · exact PMF.tsum_coe _
  induction prog using OracleComp.induction generalizing s₁ s₂ with
  | pure b =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, hpost b s₁ s₂ hrel]
  | query_bind q cont ih =>
    cases q with
    | inl k =>
      simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret]
      simp only [interp_norm, pmf_norm]
      simp only [← ProbOracleComp.runWith_eq_run_interpret]
      exact congrArg (PMF.bind _) (funext fun x => ih x s₁ s₂ hrel)
    | inr req =>
      simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret]
      simp only [interp_norm, pmf_norm]
      simp only [← ProbOracleComp.runWith_eq_run_interpret]
      dsimp only [StateT.run]
      rcases hstep req s₁ s₂ hrel with ⟨μ, hμ₁, hμ₂, hμsupp⟩ | ⟨hd₁, hd₂⟩
      · rw [← hμ₁, ← hμ₂, PMF.bind_map, PMF.bind_map]
        refine PMF.bind_congr_on_support μ _ _ fun x hx => ?_
        rcases x with ⟨a, s₁', s₂'⟩
        rcases hμsupp a s₁' s₂' hx with hrel' | ⟨hd₁', hd₂'⟩
        · exact ih a s₁' s₂' hrel'
        · dsimp only [Function.comp_def]
          rw [hkill h₁ dead₁ post₁ hdead₁_post hdead₁_mono (cont a) s₁' hd₁',
            hkill h₂ dead₂ post₂ hdead₂_post hdead₂_mono (cont a) s₂' hd₂']
      · have hL : ((h₁ req s₁).bind fun x =>
            (ProbOracleComp.runWith h₁ (cont x.1) x.2).map post₁) = PMF.pure false := by
          trans (h₁ req s₁).bind fun _ => PMF.pure false
          · exact PMF.bind_congr_on_support _ _ _ fun x hx =>
              hkill h₁ dead₁ post₁ hdead₁_post hdead₁_mono (cont x.1) x.2 (hd₁ x.1 x.2 hx)
          · exact PMF.bind_const _ _
        have hR : ((h₂ req s₂).bind fun x =>
            (ProbOracleComp.runWith h₂ (cont x.1) x.2).map post₂) = PMF.pure false := by
          trans (h₂ req s₂).bind fun _ => PMF.pure false
          · exact PMF.bind_congr_on_support _ _ _ fun x hx =>
              hkill h₂ dead₂ post₂ hdead₂_post hdead₂_mono (cont x.1) x.2 (hd₂ x.1 x.2 hx)
          · exact PMF.bind_const _ _
        rw [hL, hR]

/-- If `l.any p = true`, then `l.zipIdx.find? (fun x => p x.1)` returns an element and its valid
index. -/
theorem exists_find?_zipIdx_of_any {α : Type} (l : List α) (p : α → Bool)
    (hany : l.any p = true) :
    ∃ a i, l.zipIdx.find? (fun x => p x.1) = some (a, i) ∧ i < l.length ∧
      l[i]? = some a ∧ p a = true := by
  cases hf : l.zipIdx.find? (fun x => p x.1) with
  | none =>
    rw [List.any_eq_true] at hany
    rcases hany with ⟨a, ha, hpa⟩
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨i, hi, rfl⟩
    have hmem : (l[i], i) ∈ l.zipIdx := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hi], by simp⟩
    have := List.find?_eq_none.mp hf (l[i], i) hmem
    simp [hpa] at this
  | some x =>
    rcases x with ⟨a, i⟩
    have hpa : p a = true := List.find?_some (p := fun y : α × ℕ => p y.1) hf
    have hmem : (a, i) ∈ l.zipIdx := List.mem_of_find?_eq_some hf
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨k, hk, heq⟩
    simp only [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨l[k], k, rfl, hk, List.getElem?_eq_getElem hk, hpa⟩

/-- If `l.zipIdx.find? pred = some (a, k)`, then `k < l.length`, `l[k] = a`, and
`pred (a, k) = true`. -/
theorem spec_of_find?_zipIdx_eq_some {α : Type} {l : List α} {pred : α × ℕ → Bool}
    {a : α} {k : ℕ} (hf : l.zipIdx.find? pred = some (a, k)) :
    ∃ hk : k < l.length, l[k] = a ∧ pred (a, k) = true := by
  have hp := List.find?_some hf
  have hmem := List.mem_of_find?_eq_some hf
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨m, hm, heq⟩
  simp only [List.length_zipIdx] at hm
  simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  exact ⟨hm, rfl, hp⟩

/-- Two equal-length lists agreeing pointwise on predicate `p` yield the same first-match index in
`zipIdx.find?`. -/
theorem find?_zipIdx_map_snd_eq {α : Type} {l₁ l₂ : List α} (hlen : l₁.length = l₂.length)
    (p : α → Bool) (hpoint : ∀ k (h1 : k < l₁.length) (h2 : k < l₂.length), p l₁[k] = p l₂[k]) :
    (l₁.zipIdx.find? fun x => p x.1).map Prod.snd =
      (l₂.zipIdx.find? fun x => p x.1).map Prod.snd := by
  have hgen : ∀ (n : ℕ) (xs ys : List α), xs.length = ys.length →
      (∀ k (h1 : k < xs.length) (h2 : k < ys.length), p xs[k] = p ys[k]) →
      ((xs.zipIdx n).find? fun x => p x.1).map Prod.snd =
        ((ys.zipIdx n).find? fun x => p x.1).map Prod.snd := by
    intro n xs
    induction xs generalizing n with
    | nil => intro ys hly _; cases ys <;> simp_all
    | cons x xs ih =>
      intro ys hly hpt
      cases ys with
      | nil => simp at hly
      | cons y ys =>
        simp only [List.zipIdx_cons, List.find?_cons]
        have h0 := hpt 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at h0
        rw [h0]
        cases p y
        · exact ih (n + 1) ys (by simpa using hly) fun k hk1 hk2 =>
            hpt (k + 1) (by simpa using hk1) (by simpa using hk2)
        · rfl
  exact hgen 0 l₁ l₂ hlen hpoint

/-- Appending to a list preserves an already-found `zipIdx.find?` match. -/
theorem find?_zipIdx_append_of_some {α : Type} (l l' : List α) (pred : α × ℕ → Bool)
    {x : α × ℕ} (h : l.zipIdx.find? pred = some x) :
    (l ++ l').zipIdx.find? pred = some x := by
  have hz : (l ++ l').zipIdx = l.zipIdx ++ l'.zipIdx l.length := by
    simpa [Nat.zero_add] using List.zipIdx_append (xs := l) (ys := l') (k := 0)
  rw [hz, List.find?_append, h]
  rfl

/-- Setting `revealed := true` on a slot preserves `.any` of any reveal-independent test. -/
theorem any_set_revealed_eq (l : List BR93Slot) (idx : ℕ) (slot : BR93Slot)
    (hgi : l[idx]? = some slot) (p : BR93Slot → Bool)
    (hp : ∀ x, p { x with revealed := true } = p x) :
    (l.set idx { slot with revealed := true }).any p = l.any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_iff_getElem, List.length_set]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hpk⟩
    by_cases hki : k = idx
    · subst hki
      simp only [List.getElem_set_self] at hpk
      have hEq := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hgi)
      exact ⟨slot, ⟨k, hk, hEq⟩, by rwa [hp] at hpk⟩
    · rw [List.getElem_set_ne (Ne.symm hki)] at hpk
      exact ⟨l[k], ⟨k, hk, rfl⟩, hpk⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, hpk⟩
    by_cases hki : k = idx
    · subst hki
      have hEq := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hgi)
      exact ⟨{ slot with revealed := true }, ⟨k, hk, by simp⟩, by rw [hp, ← hEq]; exact hpk⟩
    · exact ⟨l[k], ⟨k, hk, by rw [List.getElem_set_ne (Ne.symm hki)]⟩, hpk⟩

/-- Shared stability lemma for `isTargetPair`: once `s.tested = true` and the tested slot exists,
is finished, and has a matching share in the peer table, any state transition preserving `tested`,
`testRole`, `testIdx`, `share1`, and finished `share2` preserves `isTargetPair iStar jStar`. -/
theorem isTargetPair_eq_of_mono (iStar jStar : ℕ) (s s' : BR93State)
    (ht : s.tested = true)
    (hmonoT : s'.tested = true ∧ s'.testRole = s.testRole ∧ s'.testIdx = s.testIdx)
    (hA : ∀ k (hk : k < s.alice.length), ∃ hk' : k < s'.alice.length,
      s'.alice[k].share1 = s.alice[k].share1 ∧
      (s.alice[k].phase = .finished →
        s'.alice[k].share2 = s.alice[k].share2 ∧ s'.alice[k].phase = .finished))
    (hB : ∀ k (hk : k < s.bob.length), ∃ hk' : k < s'.bob.length,
      s'.bob[k].share1 = s.bob[k].share1 ∧ s'.bob[k].share2 = s.bob[k].share2)
    (hTestEx : ∃ sl, s.getSlot s.testRole s.testIdx = some sl ∧ sl.phase = .finished)
    (hBobAuth : ∀ b ∈ s.bob, s.alice.any (fun a => a.share1 == b.share1) = true)
    (hAliAuth : ∀ a ∈ s.alice, a.phase = .finished →
      s.bob.any (fun b => b.share1 == a.share1 && b.share2 == a.share2) = true) :
    isTargetPair iStar jStar s' = isTargetPair iStar jStar s := by
  obtain ⟨tsl, htget, htfin⟩ := hTestEx
  unfold isTargetPair
  rw [ht, hmonoT.1, hmonoT.2.1, hmonoT.2.2]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hr : s.testRole with
  | left =>
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hi : (s.testIdx != iStar) = true
    · simp [hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
      simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at htget
      have hlt : s.testIdx < s.alice.length := (List.getElem?_eq_some_iff.mp htget).1
      have hslEq : s.alice[s.testIdx] = tsl :=
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans htget)
      obtain ⟨hlt', hs1, hs2⟩ := hA s.testIdx hlt
      obtain ⟨hs2', _⟩ := hs2 (by rwa [hslEq])
      rw [htget, List.getElem?_eq_getElem hlt']
      dsimp only
      rw [hs1, hs2', hslEq]
      have hany := hAliAuth tsl (List.mem_of_getElem? htget) htfin
      obtain ⟨b, j, hf, _, _, _⟩ := exists_find?_zipIdx_of_any s.bob _ hany
      rw [hf]
      have hle : s.bob.length ≤ s'.bob.length := by
        by_cases h0 : s.bob.length = 0
        · omega
        · obtain ⟨hk', _⟩ := hB (s.bob.length - 1) (by omega); omega
      have htake : ((s'.bob.take s.bob.length).zipIdx.find? fun p =>
          p.1.share1 == tsl.share1 && p.1.share2 == tsl.share2).map Prod.snd = some j := by
        have hEq := find?_zipIdx_map_snd_eq (l₁ := s'.bob.take s.bob.length) (l₂ := s.bob)
          (by simp [Nat.min_eq_left hle])
          (fun sl => sl.share1 == tsl.share1 && sl.share2 == tsl.share2)
          fun k hk1 hk2 => by
            obtain ⟨_, b1, b2⟩ := hB k hk2
            simp only [List.getElem_take, b1, b2]
        rw [hEq, hf]
        rfl
      cases hft : (s'.bob.take s.bob.length).zipIdx.find? fun p =>
          p.1.share1 == tsl.share1 && p.1.share2 == tsl.share2 with
      | none => simp [hft] at htake
      | some x =>
        simp only [hft, Option.map_some, Option.some.injEq] at htake
        have happ := find?_zipIdx_append_of_some (s'.bob.take s.bob.length)
          (s'.bob.drop s.bob.length) _ hft
        rw [List.take_append_drop] at happ
        rw [happ]
        dsimp only
        rw [htake]
  | right =>
    simp only [show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : (s.testIdx != jStar) = true
    · simp [hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
      simp only [BR93State.getSlot, hr, show (Role.right == .left) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at htget
      have hlt : s.testIdx < s.bob.length := (List.getElem?_eq_some_iff.mp htget).1
      have hslEq : s.bob[s.testIdx] = tsl :=
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans htget)
      obtain ⟨hlt', hs1, _⟩ := hB s.testIdx hlt
      rw [htget, List.getElem?_eq_getElem hlt']
      dsimp only
      rw [hs1, hslEq]
      have hany := hBobAuth tsl (List.mem_of_getElem? htget)
      obtain ⟨a, i, hf, _, _, _⟩ := exists_find?_zipIdx_of_any s.alice _ hany
      rw [hf]
      have hle : s.alice.length ≤ s'.alice.length := by
        by_cases h0 : s.alice.length = 0
        · omega
        · obtain ⟨hk', _⟩ := hA (s.alice.length - 1) (by omega); omega
      have htake : ((s'.alice.take s.alice.length).zipIdx.find? fun p =>
          p.1.share1 == tsl.share1).map Prod.snd = some i := by
        have hEq := find?_zipIdx_map_snd_eq (l₁ := s'.alice.take s.alice.length) (l₂ := s.alice)
          (by simp [Nat.min_eq_left hle]) (fun sl => sl.share1 == tsl.share1)
          fun k hk1 hk2 => by
            obtain ⟨_, a1, _⟩ := hA k hk2
            simp only [List.getElem_take, a1]
        rw [hEq, hf]
        rfl
      cases hft : (s'.alice.take s.alice.length).zipIdx.find? fun p =>
          p.1.share1 == tsl.share1 with
      | none => simp [hft] at htake
      | some x =>
        simp only [hft, Option.map_some, Option.some.injEq] at htake
        have happ := find?_zipIdx_append_of_some (s'.alice.take s.alice.length)
          (s'.alice.drop s.alice.length) _ hft
        rw [List.take_append_drop] at happ
        rw [happ]
        dsimp only
        rw [htake]

/-! ### Presampled BR93 challenger and monotonicity -/

/-- BR93 challenger variant that draws Alice's `iStar`-th exponent from `dA`, Bob's `jStar`-th
exponent from `dB`, and (when `ideal = true`) the `Test` challenge key from `dC`. -/
@[expose] noncomputable def simPreChallenger (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (dA dB dC : PMF (ZMod (F.order d))) :
    BR93Op × List Bool → StateT BR93State PMF (List Bool) :=
  fun (op, req) s =>
    match op with
    | .sendInit =>
      let dExp : PMF ℕ :=
        if s.alice.length == iStar then dA.map ZMod.val else ProbComp.eval (F.sampleExp n d)
      dExp.bind fun a =>
        let shareX := F.smul (d, a, F.encode d (F.generator d))
        let payload := encSignedDHAuthPayload (.init pkA pkB shareX)
        (ProbComp.eval (S.sign skA payload)).map fun sigA =>
          let msg1 := encSignedDHWireMsg ⟨shareX, sigA⟩
          let slot : BR93Slot := ⟨encNat a, msg1, [], shareX, [], .running, [], false⟩
          (msg1, { s with alice := s.alice ++ [slot] })
    | .sendRespond =>
      let w := decSignedDHWireMsg.decode req
      if encSignedDHWireMsg w == req &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig then
        if !(s.alice.any fun a => a.share1 == w.share) then
          PMF.pure (encBR93RespondReply ⟨[], false⟩, s)
        else
          let dExp : PMF ℕ :=
            if s.bob.length == jStar then dB.map ZMod.val else ProbComp.eval (F.sampleExp n d)
          dExp.bind fun b =>
            let shareY := F.smul (d, b, F.encode d (F.generator d))
            let payload := encSignedDHAuthPayload (.respond pkA pkB w.share shareY)
            (ProbComp.eval (S.sign skB payload)).map fun sigB =>
              let msg2 := encSignedDHWireMsg ⟨shareY, sigB⟩
              let key := F.smul (d, b, w.share)
              let slot : BR93Slot := ⟨[], req, msg2, w.share, shareY, .finished, key, false⟩
              (encBR93RespondReply ⟨msg2, true⟩, { s with bob := s.bob ++ [slot] })
      else
        PMF.pure (encBR93RespondReply ⟨[], false⟩, s)
    | _ =>
      simBR93Challenger F S n d pkA skA pkB skB false true true
        (if ideal then some (dC.map fun γ => F.encode d (γ • F.generator d)) else none)
        (op, req) s

/-- Unified structural monotonicity of `simPreChallenger`. -/
theorem simPreChallenger_step_mono (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (dA dB dC : PMF (ZMod (F.order d))) (q : BR93Op × List Bool) (s : BR93State)
    (a : List Bool) (s' : BR93State)
    (hm : (a, s') ∈
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC q s).support) :
    (s.alice.length ≤ s'.alice.length ∧
      (q.1 ≠ .sendInit → s'.alice.length = s.alice.length)) ∧
    (s.bob.length ≤ s'.bob.length ∧
      (q.1 ≠ .sendRespond → s'.bob.length = s.bob.length)) ∧
    (s.tested = true → s'.tested = true ∧ s'.testRole = s.testRole ∧ s'.testIdx = s.testIdx) ∧
    (∀ k (hk : k < s.alice.length),
      ∃ hk' : k < s'.alice.length,
        s'.alice[k].share1 = s.alice[k].share1 ∧
        (s.alice[k].phase = .finished →
          s'.alice[k].share2 = s.alice[k].share2 ∧ s'.alice[k].phase = .finished) ∧
        (s.alice[k].revealed = true → s'.alice[k].revealed = true)) ∧
    (∀ k (hk : k < s.bob.length),
      ∃ hk' : k < s'.bob.length,
        s'.bob[k].share1 = s.bob[k].share1 ∧ s'.bob[k].share2 = s.bob[k].share2 ∧
        (s.bob[k].revealed = true → s'.bob[k].revealed = true)) := by
  have hRefl (heq : s' = s) :
      (s.alice.length ≤ s'.alice.length ∧ (q.1 ≠ .sendInit → s'.alice.length = s.alice.length)) ∧
      (s.bob.length ≤ s'.bob.length ∧ (q.1 ≠ .sendRespond → s'.bob.length = s.bob.length)) ∧
      (s.tested = true → s'.tested = true ∧ s'.testRole = s.testRole ∧ s'.testIdx = s.testIdx) ∧
      (∀ k (hk : k < s.alice.length), ∃ hk' : k < s'.alice.length,
        s'.alice[k].share1 = s.alice[k].share1 ∧
        (s.alice[k].phase = .finished →
          s'.alice[k].share2 = s.alice[k].share2 ∧ s'.alice[k].phase = .finished) ∧
        (s.alice[k].revealed = true → s'.alice[k].revealed = true)) ∧
      (∀ k (hk : k < s.bob.length), ∃ hk' : k < s'.bob.length,
        s'.bob[k].share1 = s.bob[k].share1 ∧ s'.bob[k].share2 = s.bob[k].share2 ∧
        (s.bob[k].revealed = true → s'.bob[k].revealed = true)) := by
    subst heq
    exact ⟨⟨le_rfl, fun _ => rfl⟩, ⟨le_rfl, fun _ => rfl⟩, fun h => ⟨h, rfl, rfl⟩,
      fun k hk => ⟨hk, rfl, fun h => ⟨rfl, h⟩, id⟩, fun k hk => ⟨hk, rfl, rfl, id⟩⟩
  rcases q with ⟨op, req⟩
  cases op with
  | getParams =>
    simp only [simPreChallenger, simBR93Challenger, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact hRefl hm.2
  | sendInit =>
    simp only [simPreChallenger, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      Prod.mk.injEq] at hm
    rcases hm with ⟨_, _, _, _, _, rfl⟩
    refine ⟨⟨by simp, fun h => (h rfl).elim⟩, ⟨le_rfl, fun _ => rfl⟩,
      fun h => ⟨h, rfl, rfl⟩, fun k hk => ?_, fun k hk => ⟨hk, rfl, rfl, id⟩⟩
    exact ⟨by simp; omega, by rw [List.getElem_append_left hk],
      fun hf => ⟨by rw [List.getElem_append_left hk],
        by rw [List.getElem_append_left hk]; exact hf⟩,
      fun hr => by rw [List.getElem_append_left hk]; exact hr⟩
  | sendRespond =>
    simp only [simPreChallenger] at hm
    set w := decSignedDHWireMsg.decode req
    by_cases hver : (encSignedDHWireMsg w == req &&
        S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = true
    · rw [ite_eq_left hver] at hm
      by_cases hnof : (!(s.alice.any fun a => a.share1 == w.share)) = true
      · rw [ite_eq_left hnof] at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        exact hRefl hm.2
      · rw [ite_eq_right hnof] at hm
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, _, _, _, _, rfl⟩
        refine ⟨⟨le_rfl, fun _ => rfl⟩, ⟨by simp, fun h => (h rfl).elim⟩,
          fun h => ⟨h, rfl, rfl⟩, fun k hk => ⟨hk, rfl, fun hf => ⟨rfl, hf⟩, id⟩, fun k hk => ?_⟩
        exact ⟨by simp; omega, by rw [List.getElem_append_left hk],
          by rw [List.getElem_append_left hk],
          fun hr => by rw [List.getElem_append_left hk]; exact hr⟩
    · rw [ite_eq_right hver] at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      exact hRefl hm.2
  | sendFinish =>
    simp only [simPreChallenger, simBR93Challenger] at hm
    set f := decBR93FinishReq.decode req
    cases hget : s.alice[f.sessionIdx]? with
    | none =>
      rw [hget] at hm; dsimp only at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      exact hRefl hm.2
    | some slot =>
      rw [hget] at hm; dsimp only at hm
      by_cases hrun : (slot.phase == .running) = true
      · rw [ite_eq_left hrun] at hm
        split_ifs at hm
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hRefl hm.2
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩
          refine ⟨⟨by simp, fun _ => by simp⟩, ⟨le_rfl, fun _ => rfl⟩, fun h => ⟨h, rfl, rfl⟩,
            fun k hk => ?_, fun k hk => ⟨hk, rfl, rfl, id⟩⟩
          refine ⟨by simpa using hk, ?_, ?_, ?_⟩
          · by_cases hki : k = f.sessionIdx
            · have hEq : s.alice[k] = slot :=
                Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hki ▸ hget))
              subst hki; simp only [List.getElem_set_self, hEq]
            · rw [List.getElem_set_ne (Ne.symm hki)]
          · intro hfin
            by_cases hki : k = f.sessionIdx
            · have hEq : s.alice[k] = slot :=
                Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hki ▸ hget))
              rw [hEq] at hfin; simp [hfin] at hrun
            · rw [List.getElem_set_ne (Ne.symm hki)]; exact ⟨rfl, hfin⟩
          · intro hrev
            by_cases hki : k = f.sessionIdx
            · have hEq : s.alice[k] = slot :=
                Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hki ▸ hget))
              subst hki; simp only [List.getElem_set_self]
              rwa [hEq] at hrev
            · rw [List.getElem_set_ne (Ne.symm hki)]; exact hrev
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hRefl hm.2
      · rw [ite_eq_right hrun] at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hRefl hm.2
  | reveal =>
    simp only [simPreChallenger, simBR93Challenger] at hm
    set r := decBR93SessionRef.decode req
    cases hget : s.getSlot r.role r.sessionIdx with
    | none =>
      rw [hget] at hm; dsimp only at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hRefl hm.2
    | some slot =>
      rw [hget] at hm; dsimp only at hm
      split_ifs at hm
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩
        cases hr : r.role with
        | left =>
          simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at hget
          unfold BR93State.setSlot
          simp only [beq_self_eq_true, ↓reduceIte]
          refine ⟨⟨by simp, fun _ => by simp⟩, ⟨le_rfl, fun _ => trivial⟩,
            fun h => ⟨h, trivial, trivial⟩, fun k hk => ?_,
            fun k hk => ⟨hk, trivial, trivial, id⟩⟩
          refine ⟨by simpa using hk, ?_, ?_, ?_⟩
          · by_cases hki : k = r.sessionIdx
            · have hEq : s.alice[k] = slot :=
                Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hki ▸ hget))
              subst hki; simp only [List.getElem_set_self, hEq]
            · rw [List.getElem_set_ne (Ne.symm hki)]
          · intro hfin
            by_cases hki : k = r.sessionIdx
            · have hEq : s.alice[k] = slot :=
                Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hki ▸ hget))
              subst hki; simp only [List.getElem_set_self]
              rw [hEq] at hfin ⊢; exact ⟨rfl, hfin⟩
            · rw [List.getElem_set_ne (Ne.symm hki)]; exact ⟨rfl, hfin⟩
          · intro hrev
            by_cases hki : k = r.sessionIdx
            · subst hki; simp
            · rw [List.getElem_set_ne (Ne.symm hki)]; exact hrev
        | right =>
          simp only [BR93State.getSlot, hr, show (Role.right == .left) = false from rfl,
            Bool.false_eq_true, ↓reduceIte] at hget
          unfold BR93State.setSlot
          simp only [show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨le_rfl, fun _ => trivial⟩, ⟨by simp, fun _ => by simp⟩,
            fun h => ⟨h, trivial, trivial⟩,
            fun k hk => ⟨hk, trivial, fun hf => ⟨trivial, hf⟩, id⟩, fun k hk => ?_⟩
          refine ⟨by simpa using hk, ?_, ?_, ?_⟩
          · by_cases hki : k = r.sessionIdx
            · have hEq : s.bob[k] = slot :=
                Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hki ▸ hget))
              subst hki; simp only [List.getElem_set_self, hEq]
            · rw [List.getElem_set_ne (Ne.symm hki)]
          · by_cases hki : k = r.sessionIdx
            · have hEq : s.bob[k] = slot :=
                Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hki ▸ hget))
              subst hki; simp only [List.getElem_set_self, hEq]
            · rw [List.getElem_set_ne (Ne.symm hki)]
          · intro hrev
            by_cases hki : k = r.sessionIdx
            · subst hki; simp
            · rw [List.getElem_set_ne (Ne.symm hki)]; exact hrev
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hRefl hm.2
  | corrupt =>
    simp only [simPreChallenger, simBR93Challenger, Bool.false_eq_true, ↓reduceIte] at hm
    split_ifs at hm
    · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hRefl hm.2
    · cases hro : decRole.decode req
      · rw [hro] at hm; dsimp only at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩
        exact ⟨⟨le_rfl, fun _ => rfl⟩, ⟨le_rfl, fun _ => rfl⟩, fun h => ⟨h, rfl, rfl⟩,
          fun k hk => ⟨hk, rfl, fun hf => ⟨rfl, hf⟩, id⟩, fun k hk => ⟨hk, rfl, rfl, id⟩⟩
      · rw [hro] at hm; dsimp only at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩
        exact ⟨⟨le_rfl, fun _ => rfl⟩, ⟨le_rfl, fun _ => rfl⟩, fun h => ⟨h, rfl, rfl⟩,
          fun k hk => ⟨hk, rfl, fun hf => ⟨rfl, hf⟩, id⟩, fun k hk => ⟨hk, rfl, rfl, id⟩⟩
  | test =>
    simp only [simPreChallenger, simBR93Challenger] at hm
    by_cases hguard : (s.tested || s.corruptedAlice || s.corruptedBob) = true
    · rw [ite_eq_left hguard] at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hRefl hm.2
    · rw [ite_eq_right hguard] at hm
      have hnt : s.tested = false := by grind
      cases hget : s.getSlot (decBR93SessionRef.decode req).role
          (decBR93SessionRef.decode req).sessionIdx with
      | none =>
        rw [hget] at hm; dsimp only at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hRefl hm.2
      | some sl =>
        rw [hget] at hm; dsimp only at hm
        by_cases hfr : (sl.phase == .finished && !sl.revealed &&
            !s.hasPartnerRevealed (decBR93SessionRef.decode req).role sl) = true
        · rw [ite_eq_left hfr] at hm
          have hEqS : s' = { s with
              tested := true
              testRole := (decBR93SessionRef.decode req).role
              testIdx := (decBR93SessionRef.decode req).sessionIdx } := by
            cases ideal
            · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
                Prod.mk.injEq] at hm
              exact hm.2
            · simp only [↓reduceIte] at hm
              split_ifs at hm
              · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, _, _, heq⟩; exact heq.symm
              · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hm.2
          subst hEqS
          exact ⟨⟨le_rfl, fun _ => rfl⟩, ⟨le_rfl, fun _ => rfl⟩, fun h => by simp [hnt] at h,
            fun k hk => ⟨hk, rfl, fun hf => ⟨rfl, hf⟩, id⟩, fun k hk => ⟨hk, rfl, rfl, id⟩⟩
        · rw [ite_eq_right hfr] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hRefl hm.2

/-- Unified structural monotonicity of `ddhSimHandler` on `DDHSimState`. -/
theorem ddhSimHandler_step_mono (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (ctx : DDHSimCtx F) (q : BR93Op × List Bool) (ds : DDHSimState)
    (a : List Bool) (ds' : DDHSimState)
    (hm : (a, ds') ∈ (ProbComp.eval (ddhSimHandler F S ctx q ds)).support) :
    (ds.aborted = true → ds' = ds) ∧
    (ds.st.alice.length ≤ ds'.st.alice.length) ∧
    (ds.st.bob.length ≤ ds'.st.bob.length) ∧
    (ds.st.tested = true →
      ds'.st.tested = true ∧ ds'.st.testRole = ds.st.testRole ∧ ds'.st.testIdx = ds.st.testIdx) ∧
    (∀ k (hk : k < ds.st.alice.length),
      ∃ hk' : k < ds'.st.alice.length,
        ds'.st.alice[k].share1 = ds.st.alice[k].share1 ∧
        (ds.st.alice[k].phase = .finished →
          ds'.st.alice[k].share2 = ds.st.alice[k].share2 ∧
            ds'.st.alice[k].phase = .finished)) ∧
    (∀ k (hk : k < ds.st.bob.length),
      ∃ hk' : k < ds'.st.bob.length,
        ds'.st.bob[k].share1 = ds.st.bob[k].share1 ∧
        ds'.st.bob[k].share2 = ds.st.bob[k].share2) := by
  have hRefl (heq : ds' = ds) :
      (ds.aborted = true → ds' = ds) ∧
      (ds.st.alice.length ≤ ds'.st.alice.length) ∧
      (ds.st.bob.length ≤ ds'.st.bob.length) ∧
      (ds.st.tested = true →
        ds'.st.tested = true ∧ ds'.st.testRole = ds.st.testRole ∧ ds'.st.testIdx = ds.st.testIdx) ∧
      (∀ k (hk : k < ds.st.alice.length), ∃ hk' : k < ds'.st.alice.length,
        ds'.st.alice[k].share1 = ds.st.alice[k].share1 ∧
        (ds.st.alice[k].phase = .finished →
          ds'.st.alice[k].share2 = ds.st.alice[k].share2 ∧
            ds'.st.alice[k].phase = .finished)) ∧
      (∀ k (hk : k < ds.st.bob.length), ∃ hk' : k < ds'.st.bob.length,
        ds'.st.bob[k].share1 = ds.st.bob[k].share1 ∧
        ds'.st.bob[k].share2 = ds.st.bob[k].share2) := by
    subst heq
    exact ⟨fun _ => rfl, le_rfl, le_rfl, fun h => ⟨h, rfl, rfl⟩,
      fun k hk => ⟨hk, rfl, fun h => ⟨rfl, h⟩⟩, fun k hk => ⟨hk, rfl, rfl⟩⟩
  by_cases hab : ds.aborted = true
  · simp only [ddhSimHandler, hab, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact hRefl hm.2
  · rcases q with ⟨op, req⟩
    simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte] at hm
    have hna : ds.aborted = true → ds' = ds := fun h => by rw [h] at hab; exact (hab rfl).elim
    cases op with
    | getParams =>
      simp only [beq_self_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      exact hRefl hm.2
    | sendInit =>
      simp only [show (BR93Op.sendInit == .getParams) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hm
      have hApp (sl : BR93Slot) (ds'' : DDHSimState)
          (hst : ds''.st = { ds.st with alice := ds.st.alice ++ [sl] }) :
          (ds.aborted = true → ds'' = ds) ∧
          (ds.st.alice.length ≤ ds''.st.alice.length) ∧
          (ds.st.bob.length ≤ ds''.st.bob.length) ∧
          (ds.st.tested = true →
            ds''.st.tested = true ∧ ds''.st.testRole = ds.st.testRole ∧
              ds''.st.testIdx = ds.st.testIdx) ∧
          (∀ k (hk : k < ds.st.alice.length), ∃ hk' : k < ds''.st.alice.length,
            ds''.st.alice[k].share1 = ds.st.alice[k].share1 ∧
            (ds.st.alice[k].phase = .finished →
              ds''.st.alice[k].share2 = ds.st.alice[k].share2 ∧
                ds''.st.alice[k].phase = .finished)) ∧
          (∀ k (hk : k < ds.st.bob.length), ∃ hk' : k < ds''.st.bob.length,
            ds''.st.bob[k].share1 = ds.st.bob[k].share1 ∧
            ds''.st.bob[k].share2 = ds.st.bob[k].share2) := by
        rw [hst]
        refine ⟨fun h => by rw [h] at hab; exact (hab rfl).elim, by simp, le_rfl,
          fun h => ⟨h, rfl, rfl⟩, fun k hk => ?_, fun k hk => ⟨hk, rfl, rfl⟩⟩
        exact ⟨by simp; omega, by rw [List.getElem_append_left hk],
          fun hf => ⟨by rw [List.getElem_append_left hk],
            by rw [List.getElem_append_left hk]; exact hf⟩⟩
      split_ifs at hm
      · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, _, _, rfl⟩
        exact hApp _ _ rfl
      · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, _, _, _, _, rfl⟩
        exact hApp _ _ rfl
    | sendRespond =>
      simp only [show (BR93Op.sendRespond == .getParams) = false from rfl,
        show (BR93Op.sendRespond == .sendInit) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hm
      have hAppB (sl : BR93Slot) (ds'' : DDHSimState)
          (hst : ds''.st = { ds.st with bob := ds.st.bob ++ [sl] }) :
          (ds.aborted = true → ds'' = ds) ∧
          (ds.st.alice.length ≤ ds''.st.alice.length) ∧
          (ds.st.bob.length ≤ ds''.st.bob.length) ∧
          (ds.st.tested = true →
            ds''.st.tested = true ∧ ds''.st.testRole = ds.st.testRole ∧
              ds''.st.testIdx = ds.st.testIdx) ∧
          (∀ k (hk : k < ds.st.alice.length), ∃ hk' : k < ds''.st.alice.length,
            ds''.st.alice[k].share1 = ds.st.alice[k].share1 ∧
            (ds.st.alice[k].phase = .finished →
              ds''.st.alice[k].share2 = ds.st.alice[k].share2 ∧
                ds''.st.alice[k].phase = .finished)) ∧
          (∀ k (hk : k < ds.st.bob.length), ∃ hk' : k < ds''.st.bob.length,
            ds''.st.bob[k].share1 = ds.st.bob[k].share1 ∧
            ds''.st.bob[k].share2 = ds.st.bob[k].share2) := by
        rw [hst]
        refine ⟨fun h => by rw [h] at hab; exact (hab rfl).elim, le_rfl, by simp,
          fun h => ⟨h, rfl, rfl⟩, fun k hk => ⟨hk, rfl, fun hf => ⟨rfl, hf⟩⟩, fun k hk => ?_⟩
        exact ⟨by simp; omega, by rw [List.getElem_append_left hk],
          by rw [List.getElem_append_left hk]⟩
      set w := decSignedDHWireMsg.decode req
      by_cases hok : (encSignedDHWireMsg w == req &&
          S.verify ctx.pkA (encSignedDHAuthPayload (.init ctx.pkA ctx.pkB w.share)) w.sig &&
          (ds.st.alice.any fun a => a.share1 == w.share)) = true
      · rw [ite_eq_left hok] at hm
        by_cases hj : (ds.st.bob.length == ctx.jStar) = true
        · rw [ite_eq_left hj] at hm
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, _, _, rfl⟩
          exact hAppB _ _ rfl
        · rw [ite_eq_right hj] at hm
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, _, _, _, _, rfl⟩
          exact hAppB _ _ rfl
      · rw [ite_eq_right hok] at hm
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        exact hRefl hm.2
    | sendFinish =>
      simp only [show (BR93Op.sendFinish == .getParams) = false from rfl,
        show (BR93Op.sendFinish == .sendInit) = false from rfl,
        show (BR93Op.sendFinish == .sendRespond) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hm
      set f := decBR93FinishReq.decode req
      cases hget : ds.st.alice[f.sessionIdx]? with
      | none =>
        rw [hget] at hm; dsimp only at hm
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        exact hRefl hm.2
      | some slot =>
        rw [hget] at hm; dsimp only at hm
        by_cases hrun : (slot.phase == .running) = true
        · rw [ite_eq_left hrun] at hm
          have hSet (m2 s2 k : List Bool) (ds'' : DDHSimState)
              (hst : ds''.st = { ds.st with
                alice := ds.st.alice.set f.sessionIdx
                  { slot with msg2 := m2, share2 := s2, phase := .finished, sessionKey := k } }) :
              (ds.aborted = true → ds'' = ds) ∧
              (ds.st.alice.length ≤ ds''.st.alice.length) ∧
              (ds.st.bob.length ≤ ds''.st.bob.length) ∧
              (ds.st.tested = true →
                ds''.st.tested = true ∧ ds''.st.testRole = ds.st.testRole ∧
                  ds''.st.testIdx = ds.st.testIdx) ∧
              (∀ j (hj : j < ds.st.alice.length), ∃ hj' : j < ds''.st.alice.length,
                ds''.st.alice[j].share1 = ds.st.alice[j].share1 ∧
                (ds.st.alice[j].phase = .finished →
                  ds''.st.alice[j].share2 = ds.st.alice[j].share2 ∧
                    ds''.st.alice[j].phase = .finished)) ∧
              (∀ j (hj : j < ds.st.bob.length), ∃ hj' : j < ds''.st.bob.length,
                ds''.st.bob[j].share1 = ds.st.bob[j].share1 ∧
                ds''.st.bob[j].share2 = ds.st.bob[j].share2) := by
            rw [hst]
            refine ⟨fun h => by rw [h] at hab; exact (hab rfl).elim, by simp, le_rfl,
              fun h => ⟨h, rfl, rfl⟩, fun j hj => ?_, fun j hj => ⟨hj, rfl, rfl⟩⟩
            refine ⟨by simpa using hj, ?_, ?_⟩
            · by_cases hji : j = f.sessionIdx
              · have hEq := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans (hji ▸ hget))
                subst hji; simp only [List.getElem_set_self, hEq]
              · rw [List.getElem_set_ne (Ne.symm hji)]
            · intro hfin
              by_cases hji : j = f.sessionIdx
              · have hEq := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans (hji ▸ hget))
                rw [hEq] at hfin; simp [hfin] at hrun
              · rw [List.getElem_set_ne (Ne.symm hji)]; exact ⟨rfl, hfin⟩
          set w1 := decSignedDHWireMsg.decode slot.msg1
          set w2 := decSignedDHWireMsg.decode f.message
          by_cases hok : (encSignedDHWireMsg w2 == f.message &&
              S.verify ctx.pkB
                (encSignedDHAuthPayload (.respond ctx.pkA ctx.pkB w1.share w2.share)) w2.sig &&
              (ds.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share)) = true
          · rw [ite_eq_left hok] at hm
            by_cases hi : (f.sessionIdx == ctx.iStar) = true
            · rw [ite_eq_left hi] at hm
              simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact hSet _ _ _ _ rfl
            · rw [ite_eq_right hi] at hm
              simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact hSet _ _ _ _ rfl
          · rw [ite_eq_right hok] at hm
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            exact hRefl hm.2
        · rw [ite_eq_right hrun] at hm
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          exact hRefl hm.2
    | reveal =>
      simp only [show (BR93Op.reveal == .getParams) = false from rfl,
        show (BR93Op.reveal == .sendInit) = false from rfl,
        show (BR93Op.reveal == .sendRespond) = false from rfl,
        show (BR93Op.reveal == .sendFinish) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hm
      set r := decBR93SessionRef.decode req
      cases hget : ds.st.getSlot r.role r.sessionIdx with
      | none =>
        rw [hget] at hm; dsimp only at hm
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        exact hRefl hm.2
      | some slot =>
        rw [hget] at hm; dsimp only at hm
        split_ifs at hm
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩
          exact ⟨hna, le_rfl, le_rfl, fun h => ⟨h, rfl, rfl⟩,
            fun k hk => ⟨hk, rfl, fun hf => ⟨rfl, hf⟩⟩, fun k hk => ⟨hk, rfl, rfl⟩⟩
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩
          cases hr : r.role with
          | left =>
            simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at hget
            unfold BR93State.setSlot
            simp only [beq_self_eq_true, ↓reduceIte]
            refine ⟨fun h => by rw [h] at hab; exact (hab rfl).elim, by simp, le_rfl,
              fun h => ⟨h, trivial, trivial⟩, fun k hk => ?_,
              fun k hk => ⟨hk, trivial, trivial⟩⟩
            refine ⟨by simpa using hk, ?_, ?_⟩
            · by_cases hki : k = r.sessionIdx
              · have hEq := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hki ▸ hget))
                subst hki; simp only [List.getElem_set_self, hEq]
              · rw [List.getElem_set_ne (Ne.symm hki)]
            · intro hfin
              by_cases hki : k = r.sessionIdx
              · have hEq := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hki ▸ hget))
                subst hki; simp only [List.getElem_set_self]
                rw [hEq] at hfin ⊢; exact ⟨rfl, hfin⟩
              · rw [List.getElem_set_ne (Ne.symm hki)]; exact ⟨rfl, hfin⟩
          | right =>
            simp only [BR93State.getSlot, hr, show (Role.right == .left) = false from rfl,
              Bool.false_eq_true, ↓reduceIte] at hget
            unfold BR93State.setSlot
            simp only [show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun h => by rw [h] at hab; exact (hab rfl).elim, le_rfl, by simp,
              fun h => ⟨h, trivial, trivial⟩,
              fun k hk => ⟨hk, trivial, fun hf => ⟨trivial, hf⟩⟩, fun k hk => ?_⟩
            refine ⟨by simpa using hk, ?_, ?_⟩
            · by_cases hki : k = r.sessionIdx
              · have hEq := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hki ▸ hget))
                subst hki; simp only [List.getElem_set_self, hEq]
              · rw [List.getElem_set_ne (Ne.symm hki)]
            · by_cases hki : k = r.sessionIdx
              · have hEq := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hki ▸ hget))
                subst hki; simp only [List.getElem_set_self, hEq]
              · rw [List.getElem_set_ne (Ne.symm hki)]
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          exact hRefl hm.2
    | corrupt =>
      simp only [show (BR93Op.corrupt == .getParams) = false from rfl,
        show (BR93Op.corrupt == .sendInit) = false from rfl,
        show (BR93Op.corrupt == .sendRespond) = false from rfl,
        show (BR93Op.corrupt == .sendFinish) = false from rfl,
        show (BR93Op.corrupt == .reveal) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hm
      split_ifs at hm <;>
        (simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
         rcases hm with ⟨_, rfl⟩
         exact ⟨hna, le_rfl, le_rfl, fun h => ⟨h, rfl, rfl⟩,
           fun k hk => ⟨hk, rfl, fun hf => ⟨rfl, hf⟩⟩, fun k hk => ⟨hk, rfl, rfl⟩⟩)
    | test =>
      simp only [show (BR93Op.test == .getParams) = false from rfl,
        show (BR93Op.test == .sendInit) = false from rfl,
        show (BR93Op.test == .sendRespond) = false from rfl,
        show (BR93Op.test == .sendFinish) = false from rfl,
        show (BR93Op.test == .reveal) = false from rfl,
        show (BR93Op.test == .corrupt) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hm
      by_cases hguard : (ds.st.tested || ds.st.corruptedAlice || ds.st.corruptedBob) = true
      · rw [ite_eq_left hguard] at hm
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        exact hRefl hm.2
      · rw [ite_eq_right hguard] at hm
        have hnt : ds.st.tested = false := by grind
        cases hget : ds.st.getSlot (decBR93SessionRef.decode req).role
            (decBR93SessionRef.decode req).sessionIdx with
        | none =>
          rw [hget] at hm; dsimp only at hm
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          exact hRefl hm.2
        | some sl =>
          rw [hget] at hm; dsimp only at hm
          split_ifs at hm
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩
            exact ⟨hna, le_rfl, le_rfl, fun h => by simp [hnt] at h,
              fun k hk => ⟨hk, rfl, fun hf => ⟨rfl, hf⟩⟩, fun k hk => ⟨hk, rfl, rfl⟩⟩
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            exact hRefl hm.2

/-! ### Authentication reachability invariants -/

/-- Authentication reachability invariant shared by `simPreChallenger` and `ddhSimHandler`:
every Bob share was produced by Alice, every finished Alice session matches a Bob session, and
every tested slot exists and is finished. -/
@[expose] def ddhAuthInv (s : BR93State) : Prop :=
  (∀ b ∈ s.bob, s.alice.any (fun a => a.share1 == b.share1) = true) ∧
  (∀ a ∈ s.alice, (decSignedDHWireMsg.decode a.msg1).share = a.share1 ∧
    (a.phase = .finished →
      s.bob.any (fun b => b.share1 == a.share1 && b.share2 == a.share2) = true)) ∧
  (s.tested = true → ∃ sl, s.getSlot s.testRole s.testIdx = some sl ∧ sl.phase = .finished)

/-- `ddhAuthInv` is preserved by `simPreChallenger` for arbitrary presampled distributions
`dA`, `dB`, `dC`. -/
theorem simPreChallenger_ddhAuthInv_pres (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (dA dB dC : PMF (ZMod (F.order d))) (q : BR93Op × List Bool) (s : BR93State)
    (hinv : ddhAuthInv s) (a : List Bool) (s' : BR93State)
    (hm : (a, s') ∈ (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      dA dB dC q s).support) :
    ddhAuthInv s' := by
  obtain ⟨hBobA, hAliA, hTest⟩ := hinv
  rcases q with ⟨op, req⟩
  cases op with
  | getParams =>
    simp only [simPreChallenger, simBR93Challenger, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
  | sendInit =>
    simp only [simPreChallenger, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      Prod.mk.injEq] at hm
    rcases hm with ⟨_, _, _, _, _, rfl⟩
    refine ⟨fun b hb => by simp only [List.any_append, hBobA b hb, Bool.true_or],
      fun sl hsl => ?_, fun ht => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hsl
      rcases hsl with hsl | rfl
      · exact hAliA sl hsl
      · exact ⟨congrArg SignedDHWireMsg.share (decSignedDHWireMsg.decode_enc _),
          fun h => by cases h⟩
    · obtain ⟨tsl, htget, htfin⟩ := hTest ht
      refine ⟨tsl, ?_, htfin⟩
      cases hr : s.testRole
      · simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at htget ⊢
        exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp htget).1).trans htget
      · simpa [BR93State.getSlot, hr] using htget
  | sendRespond =>
    simp only [simPreChallenger] at hm
    let w := decSignedDHWireMsg.decode req
    by_cases hver : (encSignedDHWireMsg w == req &&
        S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = true
    · rw [ite_eq_left hver] at hm
      by_cases hnof : (!(s.alice.any fun a => a.share1 == w.share)) = true
      · rw [ite_eq_left hnof] at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
      · rw [ite_eq_right hnof] at hm
        have hany : (s.alice.any fun a => a.share1 == w.share) = true := by grind
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, _, _, _, _, rfl⟩
        refine ⟨fun b hb => ?_, fun sl hsl =>
          ⟨(hAliA sl hsl).1, fun hf => by
            simp only [List.any_append, (hAliA sl hsl).2 hf, Bool.true_or]⟩, fun ht => ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact hBobA b hb
          · exact hany
        · obtain ⟨tsl, htget, htfin⟩ := hTest ht
          refine ⟨tsl, ?_, htfin⟩
          cases hr : s.testRole
          · simpa [BR93State.getSlot, hr] using htget
          · simp only [BR93State.getSlot, hr, show (Role.right == .left) = false from rfl,
              Bool.false_eq_true, ↓reduceIte] at htget ⊢
            exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp htget).1).trans htget
    · rw [ite_eq_right hver] at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
  | sendFinish =>
    simp only [simPreChallenger, simBR93Challenger] at hm
    set f := decBR93FinishReq.decode req
    cases hget : s.alice[f.sessionIdx]? with
    | none =>
      rw [hget] at hm; dsimp only at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
    | some slot =>
      rw [hget] at hm; dsimp only at hm
      by_cases hrun : (slot.phase == .running) = true
      · rw [ite_eq_left hrun] at hm
        set w1 := decSignedDHWireMsg.decode slot.msg1
        set w2 := decSignedDHWireMsg.decode f.message
        by_cases hver : (encSignedDHWireMsg w2 == f.message &&
            S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig) =
            true
        · rw [ite_eq_left hver] at hm
          by_cases hnof : (true && !(s.bob.any fun b =>
              b.share1 == w1.share && b.share2 == w2.share)) = true
          · rw [ite_eq_left hnof] at hm
            simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
          · rw [ite_eq_right hnof] at hm
            have hany : (s.bob.any fun b =>
                b.share1 == w1.share && b.share2 == w2.share) = true := by grind
            simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩
            have hw1eq : w1.share = slot.share1 := (hAliA slot (List.mem_of_getElem? hget)).1
            refine ⟨fun b hb => ?_, fun sl hsl => ?_, fun ht => ?_⟩
            · have hba := hBobA b hb
              rw [List.any_eq_true] at hba ⊢
              rcases hba with ⟨sl, hsl, hsh⟩
              rw [List.mem_iff_getElem] at hsl; rcases hsl with ⟨j, hj, rfl⟩
              by_cases hji : j = f.sessionIdx
              · subst hji
                have hEq := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hget)
                let newSlot : BR93Slot :=
                  { slot with
                    msg2 := f.message
                    share2 := w2.share
                    phase := .finished
                    sessionKey := F.smul (d, ofBits slot.ephState, w2.share) }
                refine ⟨newSlot, ?_, by simpa [newSlot, hEq] using hsh⟩
                rw [List.mem_iff_getElem]
                exact ⟨f.sessionIdx, by simp [hj], by simp [newSlot]⟩
              · refine ⟨s.alice[j], ?_, hsh⟩
                rw [List.mem_iff_getElem]
                exact ⟨j, by simp [hj], by rw [List.getElem_set_ne (Ne.symm hji)]⟩
            · rw [List.mem_iff_getElem] at hsl; rcases hsl with ⟨j, hj, rfl⟩
              by_cases hji : j = f.sessionIdx
              · subst hji; simp only [List.getElem_set_self]
                exact ⟨hw1eq, fun _ => by simpa [hw1eq] using hany⟩
              · rw [List.getElem_set_ne (Ne.symm hji)]; exact hAliA _ (List.getElem_mem _)
            · obtain ⟨tsl, htget, htfin⟩ := hTest ht
              cases hr : s.testRole
              · simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at htget ⊢
                by_cases hti : s.testIdx = f.sessionIdx
                · rw [hti] at htget
                  rw [hget, Option.some.injEq] at htget; subst htget
                  simp [htfin] at hrun
                · exact ⟨tsl, by rw [List.getElem?_set_ne (Ne.symm hti)]; exact htget, htfin⟩
              · exact ⟨tsl, by simpa [BR93State.getSlot, hr] using htget, htfin⟩
        · rw [ite_eq_right hver] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
      · rw [ite_eq_right hrun] at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
  | reveal =>
    simp only [simPreChallenger, simBR93Challenger] at hm
    set r := decBR93SessionRef.decode req
    cases hget : s.getSlot r.role r.sessionIdx with
    | none =>
      rw [hget] at hm; dsimp only at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
    | some slot =>
      rw [hget] at hm; dsimp only at hm
      split_ifs at hm
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩
        cases hr : r.role with
        | left =>
          simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at hget
          simp only [BR93State.setSlot, beq_self_eq_true, ↓reduceIte]
          refine ⟨fun b hb => by
              rw [any_set_revealed_eq _ _ _ hget _ (fun _ => rfl)]; exact hBobA b hb,
            fun sl hsl => ?_, fun ht => ?_⟩
          · rw [List.mem_iff_getElem] at hsl; rcases hsl with ⟨j, hj, rfl⟩
            by_cases hji : j = r.sessionIdx
            · subst hji; simp only [List.getElem_set_self]
              exact hAliA slot (List.mem_of_getElem? hget)
            · rw [List.getElem_set_ne (Ne.symm hji)]; exact hAliA _ (List.getElem_mem _)
          · obtain ⟨tsl, htget, htfin⟩ := hTest ht
            cases htr : s.testRole
            · simp only [BR93State.getSlot, htr, beq_self_eq_true, ↓reduceIte] at htget ⊢
              by_cases hti : s.testIdx = r.sessionIdx
              · rw [hti] at htget ⊢
                rw [hget, Option.some.injEq] at htget; subst htget
                exact ⟨{ slot with revealed := true },
                  by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1], htfin⟩
              · exact ⟨tsl, by rw [List.getElem?_set_ne (Ne.symm hti)]; exact htget, htfin⟩
            · exact ⟨tsl, by simpa [BR93State.getSlot, htr] using htget, htfin⟩
        | right =>
          simp only [BR93State.getSlot, hr, show (Role.right == .left) = false from rfl,
            Bool.false_eq_true, ↓reduceIte] at hget
          simp only [BR93State.setSlot, show (Role.right == .left) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun b hb => ?_, fun sl hsl =>
            ⟨(hAliA sl hsl).1, fun hf => by
              rw [any_set_revealed_eq _ _ _ hget _ (fun _ => rfl)]; exact (hAliA sl hsl).2 hf⟩,
            fun ht => ?_⟩
          · rw [List.mem_iff_getElem] at hb; rcases hb with ⟨j, hj, rfl⟩
            by_cases hji : j = r.sessionIdx
            · subst hji; simp only [List.getElem_set_self]
              exact hBobA slot (List.mem_of_getElem? hget)
            · rw [List.getElem_set_ne (Ne.symm hji)]; exact hBobA _ (List.getElem_mem _)
          · obtain ⟨tsl, htget, htfin⟩ := hTest ht
            cases htr : s.testRole
            · exact ⟨tsl, by simpa [BR93State.getSlot, htr] using htget, htfin⟩
            · simp only [BR93State.getSlot, htr, show (Role.right == .left) = false from rfl,
                Bool.false_eq_true, ↓reduceIte] at htget ⊢
              by_cases hti : s.testIdx = r.sessionIdx
              · rw [hti] at htget ⊢
                rw [hget, Option.some.injEq] at htget; subst htget
                exact ⟨{ slot with revealed := true },
                  by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1], htfin⟩
              · exact ⟨tsl, by rw [List.getElem?_set_ne (Ne.symm hti)]; exact htget, htfin⟩
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
  | corrupt =>
    simp only [simPreChallenger, simBR93Challenger, Bool.false_eq_true, ↓reduceIte] at hm
    split_ifs at hm
    · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
    · cases hro : decRole.decode req
      · rw [hro] at hm; dsimp only at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
      · rw [hro] at hm; dsimp only at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
  | test =>
    simp only [simPreChallenger, simBR93Challenger] at hm
    let r := decBR93SessionRef.decode req
    by_cases hguard : (s.tested || s.corruptedAlice || s.corruptedBob) = true
    · rw [ite_eq_left hguard] at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
    · rw [ite_eq_right hguard] at hm
      cases hget : s.getSlot r.role r.sessionIdx with
      | none =>
        rw [hget] at hm; dsimp only at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
      | some sl =>
        rw [hget] at hm; dsimp only at hm
        by_cases hfr : (sl.phase == .finished && !sl.revealed &&
            !s.hasPartnerRevealed r.role sl) = true
        · rw [ite_eq_left hfr] at hm
          have hfin : sl.phase = .finished := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hfr; exact hfr.1.1
          have hEqS : s' = { s with
              tested := true
              testRole := r.role
              testIdx := r.sessionIdx } := by
            cases ideal
            · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
                Prod.mk.injEq] at hm
              exact hm.2
            · simp only [↓reduceIte] at hm
              split_ifs at hm
              · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, _, _, heq⟩; exact heq.symm
              · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hm.2
          subst hEqS
          refine ⟨hBobA, hAliA, fun _ => ⟨sl, ?_, hfin⟩⟩
          cases hr : r.role <;> simpa [BR93State.getSlot, hr] using hget
        · rw [ite_eq_right hfr] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩

/-- Extended reachability invariant for BR93 states produced by `simPreChallenger (pure α)
(pure β) (pure γ)`: combines `ddhAuthInv` with reveal-requires-finished, the embedded shares
at `iStar`/`jStar`, and freshness of the tested slot and its partner. -/
@[expose] def br93AuthInv (uWord vWord : List Bool) (iStar jStar : ℕ) (s : BR93State) : Prop :=
  (∀ b ∈ s.bob, s.alice.any (fun a => a.share1 == b.share1) = true) ∧
  (∀ a ∈ s.alice, (decSignedDHWireMsg.decode a.msg1).share = a.share1 ∧
    (a.revealed = true → a.phase = .finished) ∧
    (a.phase = .finished →
      s.bob.any (fun b => b.share1 == a.share1 && b.share2 == a.share2) = true)) ∧
  (∀ h : iStar < s.alice.length, s.alice[iStar].share1 = uWord) ∧
  (∀ h : jStar < s.bob.length, s.bob[jStar].share2 = vWord) ∧
  (s.tested = true →
    ∃ sl, s.getSlot s.testRole s.testIdx = some sl ∧ sl.phase = .finished ∧
      sl.revealed = false ∧ s.hasPartnerRevealed s.testRole sl = false) ∧
  (∀ b ∈ s.bob, b.phase = .finished)

/-- `br93AuthInv` is preserved by `simPreChallenger (pure α) (pure β) (pure γ)`. -/
theorem br93AuthInv_pres_pre (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) (q : BR93Op × List Bool) (s : BR93State)
    (hinv : br93AuthInv (F.encode d (α • F.generator d)) (F.encode d (β • F.generator d))
      iStar jStar s)
    (a : List Bool) (s' : BR93State)
    (hm : (a, s') ∈ (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s).support) :
    br93AuthInv (F.encode d (α • F.generator d)) (F.encode d (β • F.generator d))
      iStar jStar s' := by
  obtain ⟨hBobA, hAliA, hAiU, hBjV, hTestOk, hBobFin⟩ := hinv
  have hBase : ddhAuthInv s' :=
    simPreChallenger_ddhAuthInv_pres F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s
      ⟨hBobA, fun x hx => ⟨(hAliA x hx).1, (hAliA x hx).2.2⟩,
        fun ht => let ⟨sl, g, f, _, _⟩ := hTestOk ht; ⟨sl, g, f⟩⟩ a s' hm
  refine ⟨hBase.1, fun sl hsl => ⟨(hBase.2.1 sl hsl).1, ?_, (hBase.2.1 sl hsl).2⟩, ?_, ?_, ?_, ?_⟩
  · -- `sl.revealed = true → sl.phase = .finished`
    rcases q with ⟨op, req⟩
    cases op with
    | getParams =>
      simp only [simPreChallenger, simBR93Challenger, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact (hAliA sl hsl).2.1
    | sendInit =>
      simp only [simPreChallenger, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
        Prod.mk.injEq] at hm
      rcases hm with ⟨_, _, _, _, _, rfl⟩
      simp only [List.mem_append, List.mem_singleton] at hsl
      rcases hsl with hsl | rfl
      · exact (hAliA sl hsl).2.1
      · simp
    | sendRespond =>
      simp only [simPreChallenger] at hm
      set w := decSignedDHWireMsg.decode req
      by_cases hver : (encSignedDHWireMsg w == req &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = true
      · rw [ite_eq_left hver] at hm
        by_cases hnof : (!(s.alice.any fun a => a.share1 == w.share)) = true
        · rw [ite_eq_left hnof] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact (hAliA sl hsl).2.1
        · rw [ite_eq_right hnof] at hm
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, _, _, _, _, rfl⟩; exact (hAliA sl hsl).2.1
      · rw [ite_eq_right hver] at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact (hAliA sl hsl).2.1
    | sendFinish =>
      simp only [simPreChallenger, simBR93Challenger] at hm
      set f := decBR93FinishReq.decode req
      cases hget : s.alice[f.sessionIdx]? with
      | none =>
        rw [hget] at hm; dsimp only at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact (hAliA sl hsl).2.1
      | some slot =>
        rw [hget] at hm; dsimp only at hm
        split_ifs at hm
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact (hAliA sl hsl).2.1
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩
          rw [List.mem_iff_getElem] at hsl; rcases hsl with ⟨k, hk, rfl⟩
          by_cases hki : k = f.sessionIdx
          · subst hki; simp
          · rw [List.getElem_set_ne (Ne.symm hki)]; exact (hAliA _ (List.getElem_mem _)).2.1
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact (hAliA sl hsl).2.1
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact (hAliA sl hsl).2.1
    | reveal =>
      simp only [simPreChallenger, simBR93Challenger] at hm
      set r := decBR93SessionRef.decode req
      cases hget : s.getSlot r.role r.sessionIdx with
      | none =>
        rw [hget] at hm; dsimp only at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact (hAliA sl hsl).2.1
      | some slot =>
        rw [hget] at hm; dsimp only at hm
        by_cases hok : (slot.phase == .finished && !s.isTestedOrPartner r.role r.sessionIdx slot) =
            true
        · rw [ite_eq_left hok] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          cases hr : r.role
          · simp only [BR93State.setSlot, hr, beq_self_eq_true, ↓reduceIte] at hsl
            rw [List.mem_iff_getElem] at hsl; rcases hsl with ⟨k, hk, rfl⟩
            by_cases hki : k = r.sessionIdx
            · subst hki; simp [hok.1]
            · rw [List.getElem_set_ne (Ne.symm hki)]; exact (hAliA _ (List.getElem_mem _)).2.1
          · simp only [BR93State.setSlot, hr, show (Role.right == .left) = false from rfl,
              Bool.false_eq_true, ↓reduceIte] at hsl
            exact (hAliA sl hsl).2.1
        · rw [ite_eq_right hok] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact (hAliA sl hsl).2.1
    | corrupt =>
      simp only [simPreChallenger, simBR93Challenger, Bool.false_eq_true, ↓reduceIte] at hm
      split_ifs at hm
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact (hAliA sl hsl).2.1
      · cases hro : decRole.decode req <;>
          (rw [hro] at hm; dsimp only at hm
           simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
           rcases hm with ⟨_, rfl⟩; exact (hAliA sl hsl).2.1)
    | test =>
      have hEqA : s'.alice = s.alice := by
        simp only [simPreChallenger, simBR93Challenger] at hm
        by_cases hguard : (s.tested || s.corruptedAlice || s.corruptedBob) = true
        · rw [ite_eq_left hguard] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
        · rw [ite_eq_right hguard] at hm
          cases hget : s.getSlot (decBR93SessionRef.decode req).role
              (decBR93SessionRef.decode req).sessionIdx with
          | none =>
            rw [hget] at hm; dsimp only at hm
            simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
          | some sl =>
            rw [hget] at hm; dsimp only at hm
            by_cases hfr : (sl.phase == .finished && !sl.revealed &&
                !s.hasPartnerRevealed (decBR93SessionRef.decode req).role sl) = true
            · rw [ite_eq_left hfr] at hm
              cases ideal
              · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hm; rw [hm.2]
              · simp only [↓reduceIte] at hm
                split_ifs at hm
                · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hm
                  rcases hm with ⟨_, _, _, heq⟩; rw [← heq]
                · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
            · rw [ite_eq_right hfr] at hm
              simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
      rw [hEqA] at hsl; exact (hAliA sl hsl).2.1
  · -- `iStar < s'.alice.length → s'.alice[iStar].share1 = uWord`
    intro hlt
    by_cases hlt0 : iStar < s.alice.length
    · have hMono := simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
        (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s a s' hm
      obtain ⟨_, hs1, _, _⟩ := hMono.2.2.2.1 iStar hlt0
      exact hs1.trans (hAiU hlt0)
    · have hMono := simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
        (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s a s' hm
      rcases q with ⟨op, req⟩
      have hop : op = .sendInit := by
        by_contra hne
        have := hMono.1.2 hne
        omega
      subst hop
      simp only [simPreChallenger, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
        Prod.mk.injEq] at hm
      rcases hm with ⟨exp, hexp, _, _, _, rfl⟩
      have heq : s.alice.length = iStar := by simp at hlt; omega
      rw [List.getElem_append_right (by omega)]
      simp only [heq, Nat.sub_self, List.getElem_cons_zero]
      simp only [heq, beq_self_eq_true, ↓reduceIte, PMF.pure_map, PMF.mem_support_pure_iff] at hexp
      subst hexp
      simp only [F.smul_encode, ZMod.natCast_zmod_val]
  · -- `jStar < s'.bob.length → s'.bob[jStar].share2 = vWord`
    intro hlt
    by_cases hlt0 : jStar < s.bob.length
    · have hMono := simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
        (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s a s' hm
      obtain ⟨_, _, hs2, _⟩ := hMono.2.2.2.2 jStar hlt0
      exact hs2.trans (hBjV hlt0)
    · have hMono := simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
        (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s a s' hm
      rcases q with ⟨op, req⟩
      have hop : op = .sendRespond := by
        by_contra hne
        have := hMono.2.1.2 hne
        omega
      subst hop
      simp only [simPreChallenger] at hm
      set w := decSignedDHWireMsg.decode req
      by_cases hver : (encSignedDHWireMsg w == req &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = true
      · rw [ite_eq_left hver] at hm
        by_cases hnof : (!(s.alice.any fun a => a.share1 == w.share)) = true
        · rw [ite_eq_left hnof] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; omega
        · rw [ite_eq_right hnof] at hm
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨exp, hexp, _, _, _, rfl⟩
          have heq : s.bob.length = jStar := by simp at hlt; omega
          rw [List.getElem_append_right (by omega)]
          simp only [heq, Nat.sub_self, List.getElem_cons_zero]
          simp only [heq, beq_self_eq_true, ↓reduceIte, PMF.pure_map,
            PMF.mem_support_pure_iff] at hexp
          subst hexp
          simp only [F.smul_encode, ZMod.natCast_zmod_val]
      · rw [ite_eq_right hver] at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; omega
  · -- `s'.tested = true → ∃ sl, ...`
    intro ht
    rcases q with ⟨op, req⟩
    cases op with
    | getParams =>
      simp only [simPreChallenger, simBR93Challenger, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact hTestOk ht
    | sendInit =>
      simp only [simPreChallenger, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
        Prod.mk.injEq] at hm
      rcases hm with ⟨_, _, _, _, _, rfl⟩
      obtain ⟨tsl, htget, htfin, htrev, htnpr⟩ := hTestOk ht
      refine ⟨tsl, ?_, htfin, htrev, ?_⟩
      · cases hr : s.testRole
        · simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at htget ⊢
          exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp htget).1).trans htget
        · simpa [BR93State.getSlot, hr] using htget
      · cases hr : s.testRole
        · simpa [BR93State.hasPartnerRevealed, hr] using htnpr
        · simp only [BR93State.hasPartnerRevealed, hr, show (Role.right == .left) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, List.any_append, List.any_cons, List.any_nil,
            Bool.and_false, Bool.or_false] at htnpr ⊢
          exact htnpr
    | sendRespond =>
      simp only [simPreChallenger] at hm
      set w := decSignedDHWireMsg.decode req
      by_cases hver : (encSignedDHWireMsg w == req &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = true
      · rw [ite_eq_left hver] at hm
        by_cases hnof : (!(s.alice.any fun a => a.share1 == w.share)) = true
        · rw [ite_eq_left hnof] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact hTestOk ht
        · rw [ite_eq_right hnof] at hm
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, _, _, _, _, rfl⟩
          obtain ⟨tsl, htget, htfin, htrev, htnpr⟩ := hTestOk ht
          refine ⟨tsl, ?_, htfin, htrev, ?_⟩
          · cases hr : s.testRole
            · simpa [BR93State.getSlot, hr] using htget
            · simp only [BR93State.getSlot, hr, show (Role.right == .left) = false from rfl,
                Bool.false_eq_true, ↓reduceIte] at htget ⊢
              exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp htget).1).trans htget
          · cases hr : s.testRole
            · simp only [BR93State.hasPartnerRevealed, hr, beq_self_eq_true, ↓reduceIte,
                List.any_append, List.any_cons, List.any_nil, Bool.and_false,
                Bool.or_false] at htnpr ⊢
              exact htnpr
            · simpa [BR93State.hasPartnerRevealed, hr] using htnpr
      · rw [ite_eq_right hver] at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact hTestOk ht
    | sendFinish =>
      simp only [simPreChallenger, simBR93Challenger] at hm
      set f := decBR93FinishReq.decode req
      cases hget : s.alice[f.sessionIdx]? with
      | none =>
        rw [hget] at hm; dsimp only at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact hTestOk ht
      | some slot =>
        rw [hget] at hm; dsimp only at hm
        by_cases hrun : (slot.phase == .running) = true
        · rw [ite_eq_left hrun] at hm
          split_ifs at hm
          · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; exact hTestOk ht
          · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩
            have hslotRev : slot.revealed = false := by
              by_contra hr
              have hfin := (hAliA slot (List.mem_of_getElem? hget)).2.1 (by grind)
              simp [hfin] at hrun
            obtain ⟨tsl, htget, htfin, htrev, htnpr⟩ := hTestOk ht
            cases hr : s.testRole with
            | left =>
              simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at htget ⊢
              by_cases hti : s.testIdx = f.sessionIdx
              · rw [hti] at htget
                rw [hget, Option.some.injEq] at htget; subst htget
                simp [htfin] at hrun
              · exact ⟨tsl, by rw [List.getElem?_set_ne (Ne.symm hti)]; exact htget, htfin, htrev,
                  by simpa [BR93State.hasPartnerRevealed, hr] using htnpr⟩
            | right =>
              refine ⟨tsl, by simpa [BR93State.getSlot, hr] using htget, htfin, htrev, ?_⟩
              simp only [BR93State.hasPartnerRevealed, hr,
                show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                List.any_eq_false, List.mem_iff_getElem, List.length_set] at htnpr ⊢
              intro sl ⟨k, hk, hEq⟩
              subst hEq
              by_cases hki : k = f.sessionIdx
              · subst hki; simp [hslotRev]
              · rw [List.getElem_set_ne (Ne.symm hki)]
                exact htnpr s.alice[k] ⟨k, hk, rfl⟩
          · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; exact hTestOk ht
        · rw [ite_eq_right hrun] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact hTestOk ht
    | reveal =>
      simp only [simPreChallenger, simBR93Challenger] at hm
      set r := decBR93SessionRef.decode req
      cases hget : s.getSlot r.role r.sessionIdx with
      | none =>
        rw [hget] at hm; dsimp only at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact hTestOk ht
      | some slot =>
        rw [hget] at hm; dsimp only at hm
        by_cases hok : (slot.phase == .finished && !s.isTestedOrPartner r.role r.sessionIdx slot) =
            true
        · rw [ite_eq_left hok] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
          obtain ⟨_, hnotTP⟩ := hok
          cases hr : r.role with
          | left =>
            simp only [BR93State.setSlot, hr, beq_self_eq_true, ↓reduceIte] at ht ⊢
            obtain ⟨tsl, htget, htfin, htrev, htnpr⟩ := hTestOk ht
            cases htr : s.testRole with
            | left =>
              simp only [BR93State.isTestedOrPartner, ht, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, hr, htr, beq_self_eq_true, beq_eq_false_iff_ne] at hnotTP
              simp only [BR93State.getSlot, htr, beq_self_eq_true, ↓reduceIte] at htget ⊢
              exact ⟨tsl, by rw [List.getElem?_set_ne hnotTP]; exact htget, htfin, htrev,
                by simpa [BR93State.hasPartnerRevealed, htr] using htnpr⟩
            | right =>
              simp only [BR93State.getSlot, htr, show (Role.right == .left) = false from rfl,
                Bool.false_eq_true, ↓reduceIte] at htget
              simp only [BR93State.isTestedOrPartner, ht, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, hr, htr, show (Role.left == .right) = false from rfl,
                show (Role.right == .left) = false from rfl, htget] at hnotTP
              refine ⟨tsl, by simpa [BR93State.getSlot, htr] using htget, htfin, htrev, ?_⟩
              simp only [BR93State.hasPartnerRevealed, htr,
                show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                List.any_eq_false, List.mem_iff_getElem, List.length_set] at htnpr ⊢
              intro sl ⟨k, hk, hEq⟩
              subst hEq
              by_cases hki : k = r.sessionIdx
              · subst hki; simp only [List.getElem_set_self, Bool.and_true]
                simp only [BR93Slot.matchesPartner] at hnotTP ⊢
                exact fun h => by rw [h] at hnotTP; simp at hnotTP
              · rw [List.getElem_set_ne (Ne.symm hki)]; exact htnpr s.alice[k] ⟨k, hk, rfl⟩
          | right =>
            simp only [BR93State.setSlot, hr, show (Role.right == .left) = false from rfl,
              Bool.false_eq_true, ↓reduceIte] at ht ⊢
            obtain ⟨tsl, htget, htfin, htrev, htnpr⟩ := hTestOk ht
            cases htr : s.testRole with
            | left =>
              simp only [BR93State.getSlot, htr, beq_self_eq_true, ↓reduceIte] at htget
              simp only [BR93State.isTestedOrPartner, ht, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, hr, htr, show (Role.right == .left) = false from rfl,
                beq_self_eq_true, htget] at hnotTP
              refine ⟨tsl, by simpa [BR93State.getSlot, htr] using htget, htfin, htrev, ?_⟩
              simp only [BR93State.hasPartnerRevealed, htr, beq_self_eq_true, ↓reduceIte,
                List.any_eq_false, List.mem_iff_getElem, List.length_set] at htnpr ⊢
              intro sl ⟨k, hk, hEq⟩
              subst hEq
              by_cases hki : k = r.sessionIdx
              · subst hki; simp only [List.getElem_set_self, Bool.and_true]
                simp only [BR93Slot.matchesPartner] at hnotTP ⊢
                exact fun h => by rw [h] at hnotTP; simp at hnotTP
              · rw [List.getElem_set_ne (Ne.symm hki)]; exact htnpr s.bob[k] ⟨k, hk, rfl⟩
            | right =>
              simp only [BR93State.isTestedOrPartner, ht, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, hr, htr, beq_self_eq_true, beq_eq_false_iff_ne] at hnotTP
              simp only [BR93State.getSlot, htr, show (Role.right == .left) = false from rfl,
                Bool.false_eq_true, ↓reduceIte] at htget ⊢
              exact ⟨tsl, by rw [List.getElem?_set_ne hnotTP]; exact htget, htfin, htrev,
                by simpa [BR93State.hasPartnerRevealed, htr] using htnpr⟩
        · rw [ite_eq_right hok] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact hTestOk ht
    | corrupt =>
      simp only [simPreChallenger, simBR93Challenger, Bool.false_eq_true, ↓reduceIte] at hm
      split_ifs at hm
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact hTestOk ht
      · cases hro : decRole.decode req <;>
          (rw [hro] at hm; dsimp only at hm
           simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
           rcases hm with ⟨_, rfl⟩; exact hTestOk ht)
    | test =>
      simp only [simPreChallenger, simBR93Challenger] at hm
      let r := decBR93SessionRef.decode req
      by_cases hguard : (s.tested || s.corruptedAlice || s.corruptedBob) = true
      · rw [ite_eq_left hguard] at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact hTestOk ht
      · rw [ite_eq_right hguard] at hm
        cases hget : s.getSlot r.role r.sessionIdx with
        | none =>
          rw [hget] at hm; dsimp only at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact hTestOk ht
        | some sl =>
          rw [hget] at hm; dsimp only at hm
          by_cases hfr : (sl.phase == .finished && !sl.revealed &&
              !s.hasPartnerRevealed r.role sl) = true
          · rw [ite_eq_left hfr] at hm
            have hEqS : s' = { s with
                tested := true
                testRole := r.role
                testIdx := r.sessionIdx } := by
              cases ideal
              · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hm
                exact hm.2
              · simp only [↓reduceIte] at hm
                split_ifs at hm
                · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hm
                  rcases hm with ⟨_, _, _, heq⟩; exact heq.symm
                · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hm.2
            subst hEqS
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hfr
            refine ⟨sl, ?_, hfr.1.1, hfr.1.2, ?_⟩
            · cases hr : r.role <;> simpa [BR93State.getSlot, hr] using hget
            · cases hr : r.role <;> simpa [BR93State.hasPartnerRevealed, hr] using hfr.2
          · rw [ite_eq_right hfr] at hm
            simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; exact hTestOk ht
  · intro b hb
    rcases q with ⟨op, req⟩
    cases op with
    | getParams =>
      simp only [simPreChallenger, simBR93Challenger, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact hBobFin b hb
    | sendInit =>
      simp only [simPreChallenger, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
        Prod.mk.injEq] at hm
      rcases hm with ⟨_, _, _, _, _, rfl⟩; exact hBobFin b hb
    | sendRespond =>
      simp only [simPreChallenger] at hm
      set w := decSignedDHWireMsg.decode req
      by_cases hver : (encSignedDHWireMsg w == req &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = true
      · rw [ite_eq_left hver] at hm
        by_cases hnof : (!(s.alice.any fun a => a.share1 == w.share)) = true
        · rw [ite_eq_left hnof] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact hBobFin b hb
        · rw [ite_eq_right hnof] at hm
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, _, _, _, _, rfl⟩
          simp only [List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact hBobFin b hb
          · rfl
      · rw [ite_eq_right hver] at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact hBobFin b hb
    | sendFinish =>
      simp only [simPreChallenger, simBR93Challenger] at hm
      cases hget : s.alice[(decBR93FinishReq.decode req).sessionIdx]? with
      | none =>
        rw [hget] at hm; dsimp only at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact hBobFin b hb
      | some sl =>
        rw [hget] at hm; dsimp only at hm
        split_ifs at hm <;>
          (simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
           rcases hm with ⟨_, rfl⟩; exact hBobFin b hb)
    | reveal =>
      simp only [simPreChallenger, simBR93Challenger] at hm
      set r := decBR93SessionRef.decode req
      cases hget : s.getSlot r.role r.sessionIdx with
      | none =>
        rw [hget] at hm; dsimp only at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact hBobFin b hb
      | some sl =>
        rw [hget] at hm; dsimp only at hm
        split_ifs at hm
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩
          cases hr : r.role
          · simp only [BR93State.setSlot, hr, beq_self_eq_true, ↓reduceIte] at hb
            exact hBobFin b hb
          · simp only [BR93State.getSlot, hr, show (Role.right == .left) = false from rfl,
              Bool.false_eq_true, ↓reduceIte] at hget
            simp only [BR93State.setSlot, hr, show (Role.right == .left) = false from rfl,
              Bool.false_eq_true, ↓reduceIte] at hb
            rw [List.mem_iff_getElem] at hb; rcases hb with ⟨k, hk, rfl⟩
            by_cases hki : k = r.sessionIdx
            · subst hki; simp only [List.getElem_set_self]
              exact hBobFin sl (List.mem_of_getElem? hget)
            · rw [List.getElem_set_ne (Ne.symm hki)]; exact hBobFin _ (List.getElem_mem _)
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact hBobFin b hb
    | corrupt =>
      simp only [simPreChallenger, simBR93Challenger, Bool.false_eq_true, ↓reduceIte] at hm
      split_ifs at hm
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact hBobFin b hb
      · cases hro : decRole.decode req <;>
          (rw [hro] at hm; dsimp only at hm
           simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
           rcases hm with ⟨_, rfl⟩; exact hBobFin b hb)
    | test =>
      simp only [simPreChallenger, simBR93Challenger] at hm
      by_cases hguard : (s.tested || s.corruptedAlice || s.corruptedBob) = true
      · rw [ite_eq_left hguard] at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact hBobFin b hb
      · rw [ite_eq_right hguard] at hm
        cases hget : s.getSlot (decBR93SessionRef.decode req).role
            (decBR93SessionRef.decode req).sessionIdx with
        | none =>
          rw [hget] at hm; dsimp only at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact hBobFin b hb
        | some sl =>
          rw [hget] at hm; dsimp only at hm
          by_cases hfr : (sl.phase == .finished && !sl.revealed &&
              !s.hasPartnerRevealed (decBR93SessionRef.decode req).role sl) = true
          · rw [ite_eq_left hfr] at hm
            cases ideal
            · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
                Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact hBobFin b hb
            · simp only [↓reduceIte] at hm
              split_ifs at hm
              · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, _, _, rfl⟩; exact hBobFin b hb
              · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, rfl⟩; exact hBobFin b hb
          · rw [ite_eq_right hfr] at hm
            simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; exact hBobFin b hb

/-- `ddhAuthInv` is preserved by `ddhSimHandler`. -/
theorem ddhAuthInv_pres (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (ctx : DDHSimCtx F) (q : BR93Op × List Bool) (ds : DDHSimState) (hinv : ddhAuthInv ds.st)
    (a : List Bool) (ds' : DDHSimState)
    (hm : (a, ds') ∈ (ProbComp.eval (ddhSimHandler F S ctx q ds)).support) :
    ddhAuthInv ds'.st := by
  obtain ⟨hBobA, hAliA, hTest⟩ := hinv
  by_cases hab : ds.aborted = true
  · simp only [ddhSimHandler, hab, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
  · rcases q with ⟨op, req⟩
    simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte] at hm
    cases op with
    | getParams =>
      simp only [beq_self_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
    | sendInit =>
      simp only [show (BR93Op.sendInit == .getParams) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hm
      have hApp (eph shareX sigA : List Bool) :
          ddhAuthInv { ds.st with alice := ds.st.alice ++
            [⟨eph, encSignedDHWireMsg ⟨shareX, sigA⟩, [], shareX, [], .running, [], false⟩] } := by
        refine ⟨fun b hb => by simp only [List.any_append, hBobA b hb, Bool.true_or],
          fun sl hsl => ?_, fun ht => ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hsl
          rcases hsl with hsl | rfl
          · exact hAliA sl hsl
          · exact ⟨congrArg SignedDHWireMsg.share (decSignedDHWireMsg.decode_enc _),
              fun h => by cases h⟩
        · obtain ⟨tsl, htget, htfin⟩ := hTest ht
          refine ⟨tsl, ?_, htfin⟩
          cases hr : ds.st.testRole
          · simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at htget ⊢
            exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp htget).1).trans htget
          · simpa [BR93State.getSlot, hr] using htget
      split_ifs at hm
      · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, _, _, rfl⟩; exact hApp _ _ _
      · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, _, _, _, _, rfl⟩; exact hApp _ _ _
    | sendRespond =>
      simp only [show (BR93Op.sendRespond == .getParams) = false from rfl,
        show (BR93Op.sendRespond == .sendInit) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hm
      set w := decSignedDHWireMsg.decode req
      by_cases hok : (encSignedDHWireMsg w == req &&
          S.verify ctx.pkA (encSignedDHAuthPayload (.init ctx.pkA ctx.pkB w.share)) w.sig &&
          (ds.st.alice.any fun a => a.share1 == w.share)) = true
      · rw [ite_eq_left hok] at hm
        have hany : (ds.st.alice.any fun a => a.share1 == w.share) = true := by
          simp only [Bool.and_eq_true] at hok; exact hok.2
        have hAppB (eph msg2 shareY key : List Bool) :
            ddhAuthInv { ds.st with bob := ds.st.bob ++
              [⟨eph, req, msg2, w.share, shareY, .finished, key, false⟩] } := by
          refine ⟨fun b hb => ?_, fun sl hsl => ⟨(hAliA sl hsl).1, fun hf => by
              simp only [List.any_append, (hAliA sl hsl).2 hf, Bool.true_or]⟩, fun ht => ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hb
            rcases hb with hb | rfl
            · exact hBobA b hb
            · exact hany
          · obtain ⟨tsl, htget, htfin⟩ := hTest ht
            refine ⟨tsl, ?_, htfin⟩
            cases hr : ds.st.testRole
            · simpa [BR93State.getSlot, hr] using htget
            · simp only [BR93State.getSlot, hr, show (Role.right == .left) = false from rfl,
                Bool.false_eq_true, ↓reduceIte] at htget ⊢
              exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp htget).1).trans htget
        by_cases hj : (ds.st.bob.length == ctx.jStar) = true
        · rw [ite_eq_left hj] at hm
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, _, _, rfl⟩; exact hAppB _ _ _ _
        · rw [ite_eq_right hj] at hm
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, _, _, _, _, rfl⟩; exact hAppB _ _ _ _
      · rw [ite_eq_right hok] at hm
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
    | sendFinish =>
      simp only [show (BR93Op.sendFinish == .getParams) = false from rfl,
        show (BR93Op.sendFinish == .sendInit) = false from rfl,
        show (BR93Op.sendFinish == .sendRespond) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hm
      set f := decBR93FinishReq.decode req
      cases hget : ds.st.alice[f.sessionIdx]? with
      | none =>
        rw [hget] at hm; dsimp only at hm
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
      | some slot =>
        rw [hget] at hm; dsimp only at hm
        by_cases hrun : (slot.phase == .running) = true
        · rw [ite_eq_left hrun] at hm
          set w1 := decSignedDHWireMsg.decode slot.msg1
          set w2 := decSignedDHWireMsg.decode f.message
          by_cases hok : (encSignedDHWireMsg w2 == f.message &&
              S.verify ctx.pkB
                (encSignedDHAuthPayload (.respond ctx.pkA ctx.pkB w1.share w2.share)) w2.sig &&
              (ds.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share)) = true
          · rw [ite_eq_left hok] at hm
            have hany : (ds.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share) =
                true := by simp only [Bool.and_eq_true] at hok; exact hok.2
            have hw1eq : w1.share = slot.share1 := (hAliA slot (List.mem_of_getElem? hget)).1
            have hSet (k : List Bool) :
                ddhAuthInv { ds.st with
                  alice := ds.st.alice.set f.sessionIdx
                    { slot with
                      msg2 := f.message
                      share2 := w2.share
                      phase := .finished
                      sessionKey := k } } := by
              refine ⟨fun b hb => ?_, fun sl hsl => ?_, fun ht => ?_⟩
              · have hba := hBobA b hb
                rw [List.any_eq_true] at hba ⊢
                rcases hba with ⟨sl, hsl, hsh⟩
                rw [List.mem_iff_getElem] at hsl; rcases hsl with ⟨j, hj, rfl⟩
                by_cases hji : j = f.sessionIdx
                · subst hji
                  have hEq := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hget)
                  let newSlot : BR93Slot :=
                    { slot with
                      msg2 := f.message
                      share2 := w2.share
                      phase := .finished
                      sessionKey := k }
                  refine ⟨newSlot, ?_, by simpa [newSlot, hEq] using hsh⟩
                  rw [List.mem_iff_getElem]
                  exact ⟨f.sessionIdx, by simp [hj], by simp [newSlot]⟩
                · refine ⟨ds.st.alice[j], ?_, hsh⟩
                  rw [List.mem_iff_getElem]
                  exact ⟨j, by simp [hj], by rw [List.getElem_set_ne (Ne.symm hji)]⟩
              · rw [List.mem_iff_getElem] at hsl; rcases hsl with ⟨j, hj, rfl⟩
                by_cases hji : j = f.sessionIdx
                · subst hji; simp only [List.getElem_set_self]
                  exact ⟨hw1eq, fun _ => by simpa [hw1eq] using hany⟩
                · rw [List.getElem_set_ne (Ne.symm hji)]; exact hAliA _ (List.getElem_mem _)
              · obtain ⟨tsl, htget, htfin⟩ := hTest ht
                cases hr : ds.st.testRole
                · simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at htget ⊢
                  by_cases hti : ds.st.testIdx = f.sessionIdx
                  · rw [hti] at htget
                    rw [hget, Option.some.injEq] at htget; subst htget
                    simp [htfin] at hrun
                  · exact ⟨tsl, by rw [List.getElem?_set_ne (Ne.symm hti)]; exact htget, htfin⟩
                · exact ⟨tsl, by simpa [BR93State.getSlot, hr] using htget, htfin⟩
            by_cases hi : (f.sessionIdx == ctx.iStar) = true
            · rw [ite_eq_left hi] at hm
              simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact hSet _
            · rw [ite_eq_right hi] at hm
              simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact hSet _
          · rw [ite_eq_right hok] at hm
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
        · rw [ite_eq_right hrun] at hm
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
    | reveal =>
      simp only [show (BR93Op.reveal == .getParams) = false from rfl,
        show (BR93Op.reveal == .sendInit) = false from rfl,
        show (BR93Op.reveal == .sendRespond) = false from rfl,
        show (BR93Op.reveal == .sendFinish) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hm
      set r := decBR93SessionRef.decode req
      cases hget : ds.st.getSlot r.role r.sessionIdx with
      | none =>
        rw [hget] at hm; dsimp only at hm
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
      | some slot =>
        rw [hget] at hm; dsimp only at hm
        split_ifs at hm
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩
          cases hr : r.role with
          | left =>
            simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at hget
            simp only [BR93State.setSlot, beq_self_eq_true, ↓reduceIte]
            refine ⟨fun b hb => by
                rw [any_set_revealed_eq _ _ _ hget _ (fun _ => rfl)]; exact hBobA b hb,
              fun sl hsl => ?_, fun ht => ?_⟩
            · rw [List.mem_iff_getElem] at hsl; rcases hsl with ⟨j, hj, rfl⟩
              by_cases hji : j = r.sessionIdx
              · subst hji; simp only [List.getElem_set_self]
                exact hAliA slot (List.mem_of_getElem? hget)
              · rw [List.getElem_set_ne (Ne.symm hji)]; exact hAliA _ (List.getElem_mem _)
            · obtain ⟨tsl, htget, htfin⟩ := hTest ht
              cases htr : ds.st.testRole
              · simp only [BR93State.getSlot, htr, beq_self_eq_true, ↓reduceIte] at htget ⊢
                by_cases hti : ds.st.testIdx = r.sessionIdx
                · rw [hti] at htget ⊢
                  rw [hget, Option.some.injEq] at htget; subst htget
                  exact ⟨{ slot with revealed := true },
                    by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1], htfin⟩
                · exact ⟨tsl, by rw [List.getElem?_set_ne (Ne.symm hti)]; exact htget, htfin⟩
              · exact ⟨tsl, by simpa [BR93State.getSlot, htr] using htget, htfin⟩
          | right =>
            simp only [BR93State.getSlot, hr, show (Role.right == .left) = false from rfl,
              Bool.false_eq_true, ↓reduceIte] at hget
            simp only [BR93State.setSlot, show (Role.right == .left) = false from rfl,
              Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun b hb => ?_, fun sl hsl =>
              ⟨(hAliA sl hsl).1, fun hf => by
                rw [any_set_revealed_eq _ _ _ hget _ (fun _ => rfl)]; exact (hAliA sl hsl).2 hf⟩,
              fun ht => ?_⟩
            · rw [List.mem_iff_getElem] at hb; rcases hb with ⟨j, hj, rfl⟩
              by_cases hji : j = r.sessionIdx
              · subst hji; simp only [List.getElem_set_self]
                exact hBobA slot (List.mem_of_getElem? hget)
              · rw [List.getElem_set_ne (Ne.symm hji)]; exact hBobA _ (List.getElem_mem _)
            · obtain ⟨tsl, htget, htfin⟩ := hTest ht
              cases htr : ds.st.testRole
              · exact ⟨tsl, by simpa [BR93State.getSlot, htr] using htget, htfin⟩
              · simp only [BR93State.getSlot, htr, show (Role.right == .left) = false from rfl,
                  Bool.false_eq_true, ↓reduceIte] at htget ⊢
                by_cases hti : ds.st.testIdx = r.sessionIdx
                · rw [hti] at htget ⊢
                  rw [hget, Option.some.injEq] at htget; subst htget
                  exact ⟨{ slot with revealed := true },
                    by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1], htfin⟩
                · exact ⟨tsl, by rw [List.getElem?_set_ne (Ne.symm hti)]; exact htget, htfin⟩
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
    | corrupt =>
      simp only [show (BR93Op.corrupt == .getParams) = false from rfl,
        show (BR93Op.corrupt == .sendInit) = false from rfl,
        show (BR93Op.corrupt == .sendRespond) = false from rfl,
        show (BR93Op.corrupt == .sendFinish) = false from rfl,
        show (BR93Op.corrupt == .reveal) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hm
      split_ifs at hm <;>
        (simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
         rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩)
    | test =>
      simp only [show (BR93Op.test == .getParams) = false from rfl,
        show (BR93Op.test == .sendInit) = false from rfl,
        show (BR93Op.test == .sendRespond) = false from rfl,
        show (BR93Op.test == .sendFinish) = false from rfl,
        show (BR93Op.test == .reveal) = false from rfl,
        show (BR93Op.test == .corrupt) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hm
      let r := decBR93SessionRef.decode req
      by_cases hguard : (ds.st.tested || ds.st.corruptedAlice || ds.st.corruptedBob) = true
      · rw [ite_eq_left hguard] at hm
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
      · rw [ite_eq_right hguard] at hm
        cases hget : ds.st.getSlot r.role r.sessionIdx with
        | none =>
          rw [hget] at hm; dsimp only at hm
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩
        | some sl =>
          rw [hget] at hm; dsimp only at hm
          by_cases hfr : (sl.phase == .finished && !sl.revealed &&
              !ds.st.hasPartnerRevealed r.role sl) = true
          · rw [ite_eq_left hfr] at hm
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hfr
            refine ⟨hBobA, hAliA, fun _ => ⟨sl, ?_, hfr.1.1⟩⟩
            cases hr : r.role <;> simpa [BR93State.getSlot, hr] using hget
          · rw [ite_eq_right hfr] at hm
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; exact ⟨hBobA, hAliA, hTest⟩

end Cslib.Crypto.Protocols.AKE
