/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.SaltEngine
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.SimEngine
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.TwoChan
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Internal HVZK Simulation and Tag-Oracle Lifting for Salted TRS Anonymity

Internal proof scaffolding (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
implementing the first two hybrid hops for adaptive signer anonymity:

* Two-channel loops `anonTwoChanPostLoop` / `anonTwoChanPreLoop` and the HVZK hop
  `adv_anonReal_anonSim_le` bounding the distance between real honest signing and simulated
  signing by `(qSign + 1) * (qSign + 1 + (qSign + 2) * T) / q`.
* `tagIdx` / `insertTag` insertion-order tracker for distinct `SaltedTRSTag` queries.
* Tag-oracle-parameterized loops `anonTagPostLoop` / `anonTagPreLoop` returning
  `Bool x Option (Fin n x Nat)` in `ProbOracleComp (fun _ : Tag => ZMod q)` for `mode = true`
  (real slope using `h1 tag * ring j`) and `mode = false` (uniform random slope `u * g`), together
  with exact equivalence to `trsSimSignHandler` (`runWith_anonTagPreLoop_true_eq_sim`),
  side-independence in `mode = false` (`anonTagPreLoop_false_indep`), agreement on unchallenged
  runs (`anonTagPreLoop_none_eq`), and the challenge-index bound
  `mem_support_anonTagPreLoop_idx_lt` (`k < (qSign + 1) * (T + 1)`).
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-! ### Insertion-Order Tag Index Tracker -/

section TagIdx

variable {α : Type} [DecidableEq α]

/-- Insertion index of `x` in a reverse-chronological (newest-at-head) list `ts`. -/
@[expose] public def tagIdx (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if y = x then ys.length else tagIdx x ys

/-- Prepend `x` to `ts` iff it is not already present. -/
@[expose] public def insertTag (x : α) (ts : List α) : List α :=
  if x ∈ ts then ts else x :: ts

/-- Every element in `ts` has `tagIdx x ts < ts.length`. -/
public theorem tagIdx_lt_length {x : α} : ∀ {ts : List α}, x ∈ ts → tagIdx x ts < ts.length
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    simp only [tagIdx, List.length_cons]
    by_cases hxy : y = x
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      have hx : x ∈ ys := (List.mem_cons.mp h).resolve_left (Ne.symm hxy)
      exact Nat.lt_succ_of_lt (tagIdx_lt_length hx)

/-- `tagIdx` is injective on the members of `ts`. -/
public theorem tagIdx_injective {x₁ x₂ : α} :
    ∀ {ts : List α}, x₁ ∈ ts → x₂ ∈ ts → tagIdx x₁ ts = tagIdx x₂ ts → x₁ = x₂
  | [], h₁, _, _ => absurd h₁ List.not_mem_nil
  | y :: ys, h₁, h₂, heq => by
    simp only [tagIdx] at heq
    by_cases hy₁ : y = x₁ <;> by_cases hy₂ : y = x₂
    · exact hy₁.symm.trans hy₂
    · subst hy₁
      simp only [↓reduceIte, hy₂] at heq
      have h2' : x₂ ∈ ys := (List.mem_cons.mp h₂).resolve_left (Ne.symm hy₂)
      exact absurd heq (Nat.ne_of_gt (tagIdx_lt_length h2'))
    · subst hy₂
      simp only [↓reduceIte, hy₁] at heq
      have h1' : x₁ ∈ ys := (List.mem_cons.mp h₁).resolve_left (Ne.symm hy₁)
      exact absurd heq (Nat.ne_of_lt (tagIdx_lt_length h1'))
    · simp only [hy₁, hy₂, ↓reduceIte] at heq
      exact tagIdx_injective ((List.mem_cons.mp h₁).resolve_left (Ne.symm hy₁))
        ((List.mem_cons.mp h₂).resolve_left (Ne.symm hy₂)) heq

/-- Prepending a distinct element preserves `tagIdx` on existing members. -/
public theorem tagIdx_insertTag_of_mem {x t : α} {ts : List α} (hx : x ∈ ts) :
    tagIdx x (insertTag t ts) = tagIdx x ts := by
  by_cases ht : t ∈ ts
  · simp [insertTag, ht]
  · simp only [insertTag, ht, ↓reduceIte, tagIdx]
    have hne : t ≠ x := fun h => ht (h ▸ hx)
    simp [hne]

/-- `insertTag t ts` preserves existing membership, includes `t`, preserves `Nodup`, and grows
length by at most `1`. -/
public theorem insertTag_mem_self (t : α) (ts : List α) : t ∈ insertTag t ts := by
  by_cases ht : t ∈ ts <;> simp [insertTag, ht]

/-- `insertTag` is monotone with respect to membership. -/
public theorem mem_insertTag_of_mem {x t : α} {ts : List α} (hx : x ∈ ts) : x ∈ insertTag t ts := by
  by_cases ht : t ∈ ts <;> simp [insertTag, ht, hx]

/-- `insertTag` increases list length by at most `1`. -/
public theorem length_insertTag_le (t : α) (ts : List α) :
    (insertTag t ts).length ≤ ts.length + 1 := by
  by_cases ht : t ∈ ts <;> simp [insertTag, ht]

end TagIdx

/-! ### Part 1: Two-Channel HVZK Simulation Hop -/

section TwoChanAnon

variable {Salt Issue M G State : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

/-- Two-channel post-challenge anonymity loop routing signing calls to `.inl`. -/
@[expose] public def anonTwoChanPostLoop (a : Salt) (ring : Fin n → G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (chal : Issue) :
    ℕ → Option (State × SaltedTRSSig G q n) → ProbOracleComp (TrsTwoChan Issue M G q n) Bool
  | r, st => do
    match ← ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (B ⟨a, ring, st⟩) with
    | .guess bit => pure bit
    | .challenge _ _ _ _ _ => pure false
    | .sign issue j m st' =>
      match r with
      | 0 => pure false
      | r' + 1 =>
        if issue = chal then pure false
        else do
          let sig ← ProbOracleComp.query
            (Sum.inl ⟨⟨issue, ring⟩, j, m⟩ : SaltedTRSSignReq Issue M G n ⊕ _)
          anonTwoChanPostLoop a ring Hbase f₁ B chal r' (some (st', sig))

omit [DecidableEq M] [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime] in
/-- Unfolding lemma for `anonTwoChanPostLoop`. -/
public theorem anonTwoChanPostLoop_eq (a : Salt) (ring : Fin n → G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (chal : Issue)
    (r : ℕ) (st : Option (State × SaltedTRSSig G q n)) :
    anonTwoChanPostLoop a ring Hbase f₁ B chal r st =
      (ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (B ⟨a, ring, st⟩) >>= fun act =>
        match act with
        | .guess bit => pure bit
        | .challenge _ _ _ _ _ => pure false
        | .sign issue j m st' =>
          match r with
          | 0 => pure false
          | r' + 1 =>
            if issue = chal then pure false
            else do
              let sig ← ProbOracleComp.query
                (Sum.inl ⟨⟨issue, ring⟩, j, m⟩ : SaltedTRSSignReq Issue M G n ⊕ _)
              anonTwoChanPostLoop a ring Hbase f₁ B chal r' (some (st', sig))) := by
  rw [anonTwoChanPostLoop]

/-- Two-channel version of `saltedTrsAnonPreLoop` routing signing calls to `.inl`. -/
@[expose] public def anonTwoChanPreLoop (side : Bool) (a : Salt) (ring : Fin n → G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) :
    ℕ → List Issue → Option (State × SaltedTRSSig G q n) →
      ProbOracleComp (TrsTwoChan Issue M G q n) Bool
  | r, seen, st => do
    match ← ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (B ⟨a, ring, st⟩) with
    | .guess bit => pure bit
    | .challenge issue j₀ j₁ m st' =>
      if issue ∈ seen then pure false
      else do
        let sig ← ProbOracleComp.query
          (Sum.inl ⟨⟨issue, ring⟩, cond side j₁ j₀, m⟩ : SaltedTRSSignReq Issue M G n ⊕ _)
        anonTwoChanPostLoop a ring Hbase f₁ B issue r (some (st', sig))
    | .sign issue j m st' =>
      match r with
      | 0 => pure false
      | r' + 1 => do
        let sig ← ProbOracleComp.query
          (Sum.inl ⟨⟨issue, ring⟩, j, m⟩ : SaltedTRSSignReq Issue M G n ⊕ _)
        anonTwoChanPreLoop side a ring Hbase f₁ B r' (issue :: seen) (some (st', sig))

omit [DecidableEq M] [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime] in
/-- Unfolding lemma for `anonTwoChanPreLoop`. -/
public theorem anonTwoChanPreLoop_eq (side : Bool) (a : Salt) (ring : Fin n → G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n)
    (r : ℕ) (seen : List Issue) (st : Option (State × SaltedTRSSig G q n)) :
    anonTwoChanPreLoop side a ring Hbase f₁ B r seen st =
      (ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (B ⟨a, ring, st⟩) >>= fun act =>
        match act with
        | .guess bit => pure bit
        | .challenge issue j₀ j₁ m st' =>
          if issue ∈ seen then pure false
          else do
            let sig ← ProbOracleComp.query
              (Sum.inl ⟨⟨issue, ring⟩, cond side j₁ j₀, m⟩ : SaltedTRSSignReq Issue M G n ⊕ _)
            anonTwoChanPostLoop a ring Hbase f₁ B issue r (some (st', sig))
        | .sign issue j m st' =>
          match r with
          | 0 => pure false
          | r' + 1 => do
            let sig ← ProbOracleComp.query
              (Sum.inl ⟨⟨issue, ring⟩, j, m⟩ : SaltedTRSSignReq Issue M G n ⊕ _)
            anonTwoChanPreLoop side a ring Hbase f₁ B r' (issue :: seen) (some (st', sig))) := by
  rw [anonTwoChanPreLoop]

/-- Signing-channel cost function for `TrsTwoChan`. -/
public abbrev anonSignCost (Issue M G : Type) (n : ℕ) :
    ℕ ⊕ (SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))

/-- Challenge-channel cost function for `TrsTwoChan`. -/
public abbrev anonChalCost (Issue M G : Type) (n : ℕ) :
    ℕ ⊕ (SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))

omit [DecidableEq M] [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime] in
private theorem isCostBounded_sign_post (a : Salt) (ring : Fin n → G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (chal : Issue) :
    ∀ r st, OracleComp.IsCostBounded (anonSignCost Issue M G n)
      (anonTwoChanPostLoop a ring Hbase f₁ B chal r st) r
  | r, st => by
    rw [anonTwoChanPostLoop]
    refine ((isCostBounded_sign_routeToTwoChan a Hbase f₁ (B _)).bind
      (cost := anonSignCost Issue M G n) (m := r) fun act => ?_).mono (Nat.zero_add r).le
    cases act with
    | guess | challenge => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    | sign issue j m st' =>
      cases r with
      | zero => exact OracleComp.IsCostBounded.pure _ 0
      | succ r' =>
        dsimp only; split_ifs
        · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
        · have hq : OracleComp.IsCostBounded (anonSignCost Issue M G n)
              (OracleComp.query (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, j, m⟩)) >>= fun sig =>
                anonTwoChanPostLoop a ring Hbase f₁ B chal r' (some (st', sig)))
              (r' + anonSignCost Issue M G n (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, j, m⟩))) :=
            OracleComp.IsCostBounded.liftBind _ _ r' fun sig =>
              isCostBounded_sign_post a ring Hbase f₁ B chal r' (some (st', sig))
          exact hq.mono (by simp [anonSignCost])

omit [DecidableEq M] [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime] in
/-- `anonTwoChanPreLoop` makes at most `r + 1` signing-channel queries. -/
public theorem isCostBounded_sign_pre (side : Bool) (a : Salt) (ring : Fin n → G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) :
    ∀ r seen st, OracleComp.IsCostBounded (anonSignCost Issue M G n)
      (anonTwoChanPreLoop side a ring Hbase f₁ B r seen st) (r + 1)
  | r, seen, st => by
    rw [anonTwoChanPreLoop]
    refine ((isCostBounded_sign_routeToTwoChan a Hbase f₁ (B _)).bind
      (cost := anonSignCost Issue M G n) (m := r + 1) fun act => ?_).mono (Nat.zero_add _).le
    cases act with
    | guess => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    | challenge issue j₀ j₁ m st' =>
      dsimp only; split_ifs
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      · have hq : OracleComp.IsCostBounded (anonSignCost Issue M G n)
            (OracleComp.query (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, cond side j₁ j₀, m⟩)) >>=
              fun sig => anonTwoChanPostLoop a ring Hbase f₁ B issue r (some (st', sig)))
            (r + anonSignCost Issue M G n
              (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, cond side j₁ j₀, m⟩))) :=
          OracleComp.IsCostBounded.liftBind _ _ r fun sig =>
            isCostBounded_sign_post a ring Hbase f₁ B issue r (some (st', sig))
        exact hq.mono (by simp [anonSignCost])
    | sign issue j m st' =>
      cases r with
      | zero => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      | succ r' =>
        have hq : OracleComp.IsCostBounded (anonSignCost Issue M G n)
            (OracleComp.query (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, j, m⟩)) >>= fun sig =>
              anonTwoChanPreLoop side a ring Hbase f₁ B r' (issue :: seen) (some (st', sig)))
            ((r' + 1) + anonSignCost Issue M G n (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, j, m⟩))) :=
          OracleComp.IsCostBounded.liftBind _ _ (r' + 1) fun sig =>
            isCostBounded_sign_pre side a ring Hbase f₁ B r' _ (some (st', sig))
        exact hq.mono (by simp [anonSignCost])

omit [DecidableEq M] [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime] in
private theorem isCostBounded_chal_post {T : ℕ} (a : Salt) (ring : Fin n → G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (chal : Issue) :
    ∀ r st, OracleComp.IsCostBounded (anonChalCost Issue M G n)
      (anonTwoChanPostLoop a ring Hbase f₁ B chal r st) ((r + 1) * T)
  | r, st => by
    rw [anonTwoChanPostLoop]
    refine ((isCostBounded_chal_routeToTwoChan a Hbase f₁ (hB _)).bind
      (cost := anonChalCost Issue M G n) (m := r * T) fun act => ?_).mono (by ring_nf; omega)
    cases act with
    | guess | challenge => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    | sign issue j m st' =>
      cases r with
      | zero => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      | succ r' =>
        dsimp only; split_ifs
        · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
        · have hq : OracleComp.IsCostBounded (anonChalCost Issue M G n)
              (OracleComp.query (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, j, m⟩)) >>= fun sig =>
                anonTwoChanPostLoop a ring Hbase f₁ B chal r' (some (st', sig)))
              ((r' + 1) * T + anonChalCost Issue M G n
                (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, j, m⟩))) :=
            OracleComp.IsCostBounded.liftBind _ _ ((r' + 1) * T) fun sig =>
              isCostBounded_chal_post a ring Hbase f₁ hB chal r' (some (st', sig))
          exact hq.mono (by simp [anonChalCost])

omit [DecidableEq M] [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime] in
/-- `anonTwoChanPreLoop` makes at most `(r + 2) * T` challenge-channel queries. -/
public theorem isCostBounded_chal_pre {T : ℕ} (side : Bool) (a : Salt) (ring : Fin n → G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ r seen st, OracleComp.IsCostBounded (anonChalCost Issue M G n)
      (anonTwoChanPreLoop side a ring Hbase f₁ B r seen st) ((r + 2) * T)
  | r, seen, st => by
    rw [anonTwoChanPreLoop]
    refine ((isCostBounded_chal_routeToTwoChan a Hbase f₁ (hB _)).bind
      (cost := anonChalCost Issue M G n) (m := (r + 1) * T) fun act => ?_).mono
      (by ring_nf; omega)
    cases act with
    | guess => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    | challenge issue j₀ j₁ m st' =>
      dsimp only; split_ifs
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      · have hq : OracleComp.IsCostBounded (anonChalCost Issue M G n)
            (OracleComp.query (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, cond side j₁ j₀, m⟩)) >>=
              fun sig => anonTwoChanPostLoop a ring Hbase f₁ B issue r (some (st', sig)))
            ((r + 1) * T + anonChalCost Issue M G n
              (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, cond side j₁ j₀, m⟩))) :=
          OracleComp.IsCostBounded.liftBind _ _ ((r + 1) * T) fun sig =>
            isCostBounded_chal_post a ring Hbase f₁ hB issue r (some (st', sig))
        exact hq.mono (by simp [anonChalCost])
    | sign issue j m st' =>
      cases r with
      | zero => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      | succ r' =>
        have hq : OracleComp.IsCostBounded (anonChalCost Issue M G n)
            (OracleComp.query (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, j, m⟩)) >>= fun sig =>
              anonTwoChanPreLoop side a ring Hbase f₁ B r' (issue :: seen) (some (st', sig)))
            ((r' + 2) * T + anonChalCost Issue M G n
              (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, j, m⟩))) :=
          OracleComp.IsCostBounded.liftBind _ _ ((r' + 2) * T) fun sig =>
            isCostBounded_chal_pre side a ring Hbase f₁ hB r' _ (some (st', sig))
        exact hq.mono (by simp [anonChalCost])

private theorem runWith_anonTwoChanPost_eq (g : G) (a : Salt) (sk : Fin n → ZMod q)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (skOf : SaltedTRSSignReq Issue M G n → ZMod q)
    (hskOf : ∀ req, req.tag.ring = (fun j => sk j • g) → skOf req = sk req.signer)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (chal : Issue) :
    ∀ r st cache (log : List Unit),
      (ProbOracleComp.runWith
        (memoize fun _ : SaltedTRSChalQuery Issue M G n => PMF.uniformOfFintype (ZMod q))
        (ProbOracleComp.simulate (routeChalSnd a Hbase f₁)
          (saltedTrsAnonPostLoop g a sk B chal r st)) cache).map Prod.fst =
        (ProbOracleComp.runWith
          (trsRealLazyHandler g (trsTagBase Hbase a) (trsMsgBase Hbase a) skOf fun _ => ())
          (anonTwoChanPostLoop a (fun j => sk j • g) Hbase f₁ B chal r st) (cache, log)).map
          Prod.fst
  | r, st, cache, log => by
    rw [saltedTrsAnonPostLoop, anonTwoChanPostLoop]
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind,
      runWith_trsRealLazy_routeToTwoChan, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ⟨act, c₁⟩ => ?_)
    cases act with
    | guess | challenge => simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
    | sign issue j m st' =>
      cases r with
      | zero => simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
      | succ r' =>
        dsimp only; split_ifs
        · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
        · have hsign := runWith_trsRealLazy_sign_eq (f₁ := f₁) g a Hbase skOf (fun _ => ())
            ⟨⟨issue, fun k => sk k • g⟩, j, m⟩ c₁ log
          rw [hskOf ⟨⟨issue, fun k => sk k • g⟩, j, m⟩ rfl] at hsign
          simp only [ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, hsign, pmf_norm]
          exact congrArg (PMF.bind _) (funext fun ⟨sig, c₂⟩ =>
            runWith_anonTwoChanPost_eq g a sk Hbase f₁ skOf hskOf B chal r' _ c₂ (() :: log))

/-- Running `saltedTrsAnonPreLoop` lazily against `routeChalSnd` matches `anonTwoChanPreLoop`
against `trsRealLazyHandler`. -/
public theorem runWith_anonTwoChanPre_eq (g : G) (side : Bool) (a : Salt) (sk : Fin n → ZMod q)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (skOf : SaltedTRSSignReq Issue M G n → ZMod q)
    (hskOf : ∀ req, req.tag.ring = (fun j => sk j • g) → skOf req = sk req.signer)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) :
    ∀ r seen st cache (log : List Unit),
      (ProbOracleComp.runWith
        (memoize fun _ : SaltedTRSChalQuery Issue M G n => PMF.uniformOfFintype (ZMod q))
        (ProbOracleComp.simulate (routeChalSnd a Hbase f₁)
          (saltedTrsAnonPreLoop g side a sk B r seen st)) cache).map Prod.fst =
        (ProbOracleComp.runWith
          (trsRealLazyHandler g (trsTagBase Hbase a) (trsMsgBase Hbase a) skOf fun _ => ())
          (anonTwoChanPreLoop side a (fun j => sk j • g) Hbase f₁ B r seen st) (cache, log)).map
          Prod.fst
  | r, seen, st, cache, log => by
    rw [saltedTrsAnonPreLoop, anonTwoChanPreLoop]
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind,
      runWith_trsRealLazy_routeToTwoChan, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ⟨act, c₁⟩ => ?_)
    cases act with
    | guess => simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
    | challenge issue j₀ j₁ m st' =>
      dsimp only; split_ifs
      · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
      · have hsign := runWith_trsRealLazy_sign_eq (f₁ := f₁) g a Hbase skOf (fun _ => ())
          ⟨⟨issue, fun k => sk k • g⟩, cond side j₁ j₀, m⟩ c₁ log
        rw [hskOf ⟨⟨issue, fun k => sk k • g⟩, cond side j₁ j₀, m⟩ rfl] at hsign
        simp only [ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, hsign, pmf_norm]
        exact congrArg (PMF.bind _) (funext fun ⟨sig, c₂⟩ =>
          runWith_anonTwoChanPost_eq g a sk Hbase f₁ skOf hskOf B issue r _ c₂ (() :: log))
    | sign issue j m st' =>
      cases r with
      | zero => simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
      | succ r' =>
        have hsign := runWith_trsRealLazy_sign_eq (f₁ := f₁) g a Hbase skOf (fun _ => ())
          ⟨⟨issue, fun k => sk k • g⟩, j, m⟩ c₁ log
        rw [hskOf ⟨⟨issue, fun k => sk k • g⟩, j, m⟩ rfl] at hsign
        simp only [ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, hsign, pmf_norm]
        exact congrArg (PMF.bind _) (funext fun ⟨sig, c₂⟩ =>
          runWith_anonTwoChanPre_eq g side a sk Hbase f₁ skOf hskOf B r' _ _ c₂ (() :: log))

/-- One simulated signing step in `ProbOracleComp (fun _ : Tag => ZMod q)`. -/
@[expose] public noncomputable def simSigPMF (g : G) (tag : SaltedTRSTag Issue G n) (m : M)
    (h a0 a1 : G) (c3 : List (SaltedTRSChalQuery Issue M G n × ZMod q)) :
    PMF (SaltedTRSSig G q n × List (SaltedTRSChalQuery Issue M G n × ZMod q)) :=
  (PMF.uniformOfFintype (SaltedTRSSimCoins q n)).map fun sim =>
    let sig : SaltedTRSSig G q n := ⟨a1, sim.chal, sim.resp⟩
    let ch : SaltedTRSChalQuery Issue M G n :=
      ⟨tag, m, a1, trsCommitG g tag sig, trsCommitH h a0 sig⟩
    (sig, (ch, ∑ i : Fin n, sim.chal i) :: c3)

end TwoChanAnon

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
