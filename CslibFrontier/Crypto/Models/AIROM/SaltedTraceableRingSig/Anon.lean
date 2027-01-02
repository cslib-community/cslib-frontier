/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Games
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.AnonDDHCouple
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adaptive Signer Anonymity of Salted Traceable Ring Signatures in `BF-ROM` and `AI-ROM`

This module proves concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` adaptive `qSign`-signing-query
distinct-issue signer-anonymity reduction steps for the salted Fujisaki-Suzuki traceable ring
signature:

* `saltedTrsAnonDDHGame`: transparently exposed (`@[expose]`) trapdoor-free DDH game indexed by
  `real side : Bool` (returning `PMF.pure false` when `n = 0`). Samples a fresh salt `a`, a
  challenge signer slot `jStar : Fin n`, a challenge tag-query slot
  `idxStar : Fin ((qSign + 1) * (T + 1))`, and scalars `x, y, z` in `ZMod q`, embeds
  `pkStar = x * g` at `ring jStar`, answers the `idxStar`-th distinct `H_1` query with `Y = y * g`
  (never revealing `x`, `y`, or `z`), simulates all non-challenge signing queries via special-HVZK,
  and on the challenge query for `jStar` at slot `idxStar` uses `Z = (x * y) * g` (`real = true`) or
  `Z = z * g` (`real = false`).
* `bfrom_saltedTrsAnon_le`: for cyclic prime-order `(G, g)` (`Bijective (w => w * g)`) with `n < q`,
  `Adv(saltedTrsAnonExperiment false, saltedTrsAnonExperiment true) <=`
  `  (1 + 2 * loss) * (P / |Salt|) + 2 * (qSign + 1) * (qSign + 1 + (qSign + 2) * T) / q +`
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

section AnonDDHGameDef

variable {Salt Issue M G State : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

/-- Trapdoor-free lazy tag oracle for `saltedTrsAnonDDHGame`: answers the `idxStar`-th distinct
tag with `(Y, none)` and all other distinct tags with fresh uniform `(r * g, some r)`. -/
@[expose] public noncomputable def saltedTrsAnonDDHTagStep (g : G) (idxStar : ℕ) (Y : G)
    (tag : SaltedTRSTag Issue G n) (cs : List (SaltedTRSTag Issue G n × Option (ZMod q))) :
    PMF ((G × Option (ZMod q)) × List (SaltedTRSTag Issue G n × Option (ZMod q))) :=
  match cs.lookup tag with
  | some none => PMF.pure ((Y, none), cs)
  | some (some r) => PMF.pure ((r • g, some r), cs)
  | none =>
    if cs.length = idxStar then PMF.pure ((Y, none), (tag, none) :: cs)
    else (PMF.uniformOfFintype (ZMod q)).map fun r => ((r • g, some r), (tag, some r) :: cs)

/-- Stateful oracle handler for `saltedTrsAnonDDHGame`, memoizing `H_3` lazily and routing `H_1`
at salt `a` through `saltedTrsAnonDDHTagStep`. Never receives `x`, `y`, or `z`. -/
@[expose] public noncomputable def saltedTrsAnonDDHOracle (g : G) (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) (idxStar : ℕ) (Y : G) :
    SaltedTRSDomain Salt Issue M G n →
      StateT (List (SaltedTRSChalQuery Issue M G n × ZMod q) ×
        List (SaltedTRSTag Issue G n × Option (ZMod q))) PMF (SaltedTRSOut G q)
  | (a', .inl (.inl tag)) => fun (c3, cs) =>
    if a' = a then
      (saltedTrsAnonDDHTagStep g idxStar Y tag cs).map fun (out, cs') =>
        ((out.1, h1s tag), (c3, cs'))
    else PMF.pure (H₀ (a', .inl (.inl tag)), (c3, cs))
  | (a', .inr ch) => fun (c3, cs) =>
    if a' = a then
      (match c3.lookup ch with
        | some c => PMF.pure (c, c3)
        | none => (PMF.uniformOfFintype (ZMod q)).bind fun c => PMF.pure (c, (ch, c) :: c3)).map
        fun (c, c3') => ((f₁ ch, c), (c3', cs))
    else PMF.pure (H₀ (a', .inr ch), (c3, cs))
  | d => fun st => PMF.pure (H₀ d, st)

/-- Special-HVZK simulated signing step used inside `saltedTrsAnonDDHGame`. -/
@[expose] public noncomputable def saltedTrsAnonDDHSimSig (g : G) (tag : SaltedTRSTag Issue G n)
    (m : M) (h a0 a1 : G) (c3 : List (SaltedTRSChalQuery Issue M G n × ZMod q)) :
    PMF (SaltedTRSSig G q n × List (SaltedTRSChalQuery Issue M G n × ZMod q)) :=
  (PMF.uniformOfFintype (SaltedTRSSimCoins q n)).map fun sim =>
    let sig : SaltedTRSSig G q n := ⟨a1, sim.chal, sim.resp⟩
    let ch : SaltedTRSChalQuery Issue M G n :=
      ⟨tag, m, a1, trsCommitG g tag sig, trsCommitH h a0 sig⟩
    (sig, (ch, ∑ i : Fin n, sim.chal i) :: c3)

/-- Post-challenge loop of `saltedTrsAnonDDHGame` (never receives `x`, `y`, `z`, or `Z`). -/
@[expose] public noncomputable def saltedTrsAnonDDHPostLoop (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n)
    (idxStar : ℕ) (Y : G) (chal : Issue) :
    ℕ → Option (State × SaltedTRSSig G q n) →
      List (SaltedTRSChalQuery Issue M G n × ZMod q) ×
        List (SaltedTRSTag Issue G n × Option (ZMod q)) → PMF Bool
  | r, st, (c3, cs) =>
    (ProbOracleComp.runWith (saltedTrsAnonDDHOracle g a H₀ h1s f₁ idxStar Y)
      (B ⟨a, ring, st⟩) (c3, cs)).bind fun (act, (c3₁, cs₁)) =>
      match act with
      | .guess bit => PMF.pure bit
      | .challenge _ _ _ _ _ => PMF.pure false
      | .sign issue j m st' =>
        match r with
        | 0 => PMF.pure false
        | r' + 1 =>
          if issue = chal then PMF.pure false
          else
            (saltedTrsAnonDDHTagStep g idxStar Y ⟨issue, ring⟩ cs₁).bind fun
              | ((_, none), _) => PMF.pure false
              | ((_, some rTag), cs₂) =>
                let a0 := trsMsgBase H₀ a ⟨issue, ring⟩ m
                let a1 := (trsPoint q j)⁻¹ • (rTag • ring j - a0)
                (saltedTrsAnonDDHSimSig g ⟨issue, ring⟩ m (rTag • g) a0 a1 c3₁).bind
                  fun (sig, c3₂) =>
                    saltedTrsAnonDDHPostLoop g a ring H₀ h1s f₁ B idxStar Y chal r'
                      (some (st', sig)) (c3₂, cs₂)

/-- Pre-challenge loop of `saltedTrsAnonDDHGame` receiving only `(ring, jStar, idxStar, Y, Z)`. -/
@[expose] public noncomputable def saltedTrsAnonDDHPreLoop (g : G) (side : Bool) (a : Salt)
    (ring : Fin n → G) (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n)
    (jStar : Fin n) (idxStar : ℕ) (Y Z : G) :
    ℕ → List Issue → Option (State × SaltedTRSSig G q n) →
      List (SaltedTRSChalQuery Issue M G n × ZMod q) ×
        List (SaltedTRSTag Issue G n × Option (ZMod q)) → PMF Bool
  | r, seen, st, (c3, cs) =>
    (ProbOracleComp.runWith (saltedTrsAnonDDHOracle g a H₀ h1s f₁ idxStar Y)
      (B ⟨a, ring, st⟩) (c3, cs)).bind fun (act, (c3₁, cs₁)) =>
      match act with
      | .guess _ => PMF.pure false
      | .challenge issue j₀ j₁ m st' =>
        if issue ∈ seen then PMF.pure false
        else if cond side j₁ j₀ = jStar then
          (saltedTrsAnonDDHTagStep g idxStar Y ⟨issue, ring⟩ cs₁).bind fun
            | ((_, some _), _) => PMF.pure false
            | ((_, none), cs₂) =>
              let a0 := trsMsgBase H₀ a ⟨issue, ring⟩ m
              let a1 := (trsPoint q jStar)⁻¹ • (Z - a0)
              (saltedTrsAnonDDHSimSig g ⟨issue, ring⟩ m Y a0 a1 c3₁).bind fun (sig, c3₂) =>
                saltedTrsAnonDDHPostLoop g a ring H₀ h1s f₁ B idxStar Y issue r
                  (some (st', sig)) (c3₂, cs₂)
        else PMF.pure false
      | .sign issue j m st' =>
        match r with
        | 0 => PMF.pure false
        | r' + 1 =>
          (saltedTrsAnonDDHTagStep g idxStar Y ⟨issue, ring⟩ cs₁).bind fun
            | ((_, none), _) => PMF.pure false
            | ((_, some rTag), cs₂) =>
              let a0 := trsMsgBase H₀ a ⟨issue, ring⟩ m
              let a1 := (trsPoint q j)⁻¹ • (rTag • ring j - a0)
              (saltedTrsAnonDDHSimSig g ⟨issue, ring⟩ m (rTag • g) a0 a1 c3₁).bind
                fun (sig, c3₂) =>
                  saltedTrsAnonDDHPreLoop g side a ring H₀ h1s f₁ B jStar idxStar Y Z r'
                    (issue :: seen) (some (st', sig)) (c3₂, cs₂)

end AnonDDHGameDef

/-- Trapdoor-free DDH game for adaptive distinct-issue signer anonymity of salted TRS.
For `n > 0`, samples `a`, `jStar : Fin n`, `idxStar : Fin ((qSign + 1) * (T + 1))`, and
`x, y, z <- ZMod q`, embeds `pkStar = x * g` at `ring jStar`, passes only
`(ring, Y = y * g, Z = if real then (x * y) * g else z * g)` (never `x`, `y`, or `z`) to
`saltedTrsAnonDDHPreLoop` for challenge bit `side`. Returns `PMF.pure false` when `n = 0`.
Carries no adversary or distinguisher efficiency certificate (#25914). -/
@[expose] public noncomputable def saltedTrsAnonDDHGame {Salt Issue M G State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Issue] [DecidableEq Issue]
    [Fintype M] [DecidableEq M] [AddCommGroup G] [Fintype G] [DecidableEq G] {P : ℕ}
    (q n : ℕ) [Module (ZMod q) G] [Fact q.Prime] (g : G) (qSign T : ℕ) (real side : Bool)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) : Game :=
  if hn : 0 < n then
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype (Fin n)).bind fun jStar =>
        (PMF.uniformOfFintype (Fin ((qSign + 1) * (T + 1)))).bind fun idxStar =>
          (PMF.uniformOfFintype (ZMod q)).bind fun x =>
            (PMF.uniformOfFintype (ZMod q)).bind fun y =>
              (PMF.uniformOfFintype (ZMod q)).bind fun z =>
                (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rRing =>
                  O.toPMF.bind fun H₀ =>
                    (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
                      (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
                        let ring : Fin n → G := Function.update (fun j => rRing j • g) jStar (x • g)
                        let Z : G := if real then (x * y) • g else z • g
                        saltedTrsAnonDDHPreLoop g side a ring H₀ h1s f₁ B jStar idxStar.val (y • g)
                          Z qSign [] none ([], [])
  else PMF.pure false

/-! ### Anonymity Reduction Theorems -/

section AnonBounds

variable {Salt Issue M G State : Type} {q n : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

omit [Fintype Salt] [Nonempty Salt] [Fintype Issue] [Fintype M] [Fintype G] in
private theorem saltedTrsAnonDDHOracle_eq (g : G) (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (idxStar : ℕ) (Y : G) :
    saltedTrsAnonDDHOracle (Issue := Issue) (M := M) (q := q) (n := n) g a H₀ h1s f₁ idxStar Y =
      ddhOracleHandler g a H₀ h1s f₁ idxStar Y :=
  funext fun d => funext fun ⟨c3, cs⟩ => by
    rcases d with ⟨a', (tag | km) | ch⟩
    · rfl
    · rfl
    · by_cases ha : a' = a
      · simp only [saltedTrsAnonDDHOracle, ddhOracleHandler, ha, ↓reduceIte, memoize]
        cases c3.lookup ch <;> rfl
      · simp only [saltedTrsAnonDDHOracle, ddhOracleHandler, ha, ↓reduceIte]

private theorem saltedTrsAnonDDHGame_eq_bind {P : ℕ} (hn : 0 < n) (g : G) (qSign T : ℕ)
    (real side : Bool)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) :
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    saltedTrsAnonDDHGame q n g qSign T real side O B =
      (PMF.uniformOfFintype Salt).bind (anonDDHOfSalt g qSign T real side O B) := by
  have hpost : ∀ a ring H₀ h1s f₁ idxStar Y chal r st s,
      saltedTrsAnonDDHPostLoop g a ring H₀ h1s f₁ B idxStar Y chal r st s =
        anonDDHPostLoop g a ring H₀ h1s f₁ B idxStar Y chal r st s := by
    intro a ring H₀ h1s f₁ idxStar Y chal r
    induction r with
    | zero =>
      intro st ⟨c3, cs⟩
      rw [saltedTrsAnonDDHPostLoop, anonDDHPostLoop, saltedTrsAnonDDHOracle_eq]
      rfl
    | succ r' ih =>
      intro st ⟨c3, cs⟩
      rw [saltedTrsAnonDDHPostLoop, anonDDHPostLoop, saltedTrsAnonDDHOracle_eq]
      refine congrArg (PMF.bind _) (funext fun ⟨act, _, _⟩ => ?_)
      cases act with
      | guess | challenge => rfl
      | sign =>
        dsimp only
        split_ifs
        · rfl
        · exact congrArg (PMF.bind _) (funext fun ⟨⟨_, o⟩, _⟩ => o.casesOn rfl fun _ =>
            congrArg (PMF.bind _) (funext fun ⟨sig, c3₂⟩ => ih (some (_, sig)) (c3₂, _)))
  have hpre : ∀ a ring H₀ h1s f₁ jStar idxStar Y Z r seen st s,
      saltedTrsAnonDDHPreLoop g side a ring H₀ h1s f₁ B jStar idxStar Y Z r seen st s =
        anonDDHPreLoop g side a ring H₀ h1s f₁ B jStar idxStar Y Z r seen st s := by
    intro a ring H₀ h1s f₁ jStar idxStar Y Z r
    induction r with
    | zero =>
      intro seen st ⟨c3, cs⟩
      rw [saltedTrsAnonDDHPreLoop, anonDDHPreLoop, saltedTrsAnonDDHOracle_eq]
      refine congrArg (PMF.bind _) (funext fun ⟨act, _, _⟩ => ?_)
      cases act with
      | guess | sign => rfl
      | challenge =>
        dsimp only
        split_ifs
        · rfl
        · exact congrArg (PMF.bind _) (funext fun ⟨⟨_, o⟩, _⟩ => o.casesOn
            (congrArg (PMF.bind _) (funext fun _ => hpost _ _ _ _ _ _ _ _ _ _ _)) fun _ => rfl)
        · rfl
    | succ r' ih =>
      intro seen st ⟨c3, cs⟩
      rw [saltedTrsAnonDDHPreLoop, anonDDHPreLoop, saltedTrsAnonDDHOracle_eq]
      refine congrArg (PMF.bind _) (funext fun ⟨act, _, _⟩ => ?_)
      cases act with
      | guess => rfl
      | challenge =>
        dsimp only
        split_ifs
        · rfl
        · exact congrArg (PMF.bind _) (funext fun ⟨⟨_, o⟩, _⟩ => o.casesOn
            (congrArg (PMF.bind _) (funext fun _ => hpost _ _ _ _ _ _ _ _ _ _ _)) fun _ => rfl)
        · rfl
      | sign =>
        exact congrArg (PMF.bind _) (funext fun ⟨⟨_, o⟩, _⟩ => o.casesOn rfl fun _ =>
          congrArg (PMF.bind _) (funext fun ⟨sig, c3₂⟩ => ih _ (some (_, sig)) (c3₂, _)))
  unfold saltedTrsAnonDDHGame
  simp only [hn, ↓reduceDIte]
  simp_rw [hpre]
  rfl

/-- **Concrete `(P, T)`-`BF-ROM` adaptive distinct-issue signer-anonymity reduction.** -/
public theorem bfrom_saltedTrsAnon_le {P T : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (qSign : ℕ)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedTrsAnonExperiment q n g false qSign) B)
      (bfromGame O (saltedTrsAnonExperiment q n g true qSign) B) : ℝ) ≤
      ((1 + 2 * (n * ((qSign + 1) * (T + 1))) : ℕ) : ℝ) * ((P : ℝ) / (Fintype.card Salt : ℝ)) +
        ((2 * ((qSign + 1) * (qSign + 1 + (qSign + 2) * T)) : ℕ) : ℝ) / (q : ℝ) +
        ((n * ((qSign + 1) * (T + 1)) : ℕ) : ℝ) *
          ((Game.advantage (saltedTrsAnonDDHGame q n g qSign T true false O B)
            (saltedTrsAnonDDHGame q n g qSign T false false O B) : ℝ) +
          (Game.advantage (saltedTrsAnonDDHGame q n g qSign T true true O B)
            (saltedTrsAnonDDHGame q n g qSign T false true O B) : ℝ)) := by
  by_cases hn : 0 < n
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have hprob (s : Bool) : bfromGame O (saltedTrsAnonExperiment q n g s qSign) B =
        (PMF.uniformOfFintype Salt).bind fun a =>
          evalAgainstOracle O.toPMF (saltedTrsAnonBody g s qSign B a) := by
      simp only [bfromGame, saltedTrsAnonExperiment, evalAgainstOracle, run_bind, run_sample,
        ProbComp.eval_bind, ProbComp.eval_uniform]
      exact PMF.bind_comm _ _ _
    rw [hprob false, hprob true,
      saltedTrsAnonDDHGame_eq_bind hn g qSign T true false O B,
      saltedTrsAnonDDHGame_eq_bind hn g qSign T false false O B,
      saltedTrsAnonDDHGame_eq_bind hn g qSign T true true O B,
      saltedTrsAnonDDHGame_eq_bind hn g qSign T false true O B]
    have hbd := bfrom_trs_dist_pair_le O
      (fun s a => evalAgainstOracle O.toPMF (saltedTrsAnonBody g s qSign B a))
      (fun r s a => anonDDHOfSalt g qSign T r s O B a)
      (L := ((n * anonTagSlots qSign T : ℕ) : ℝ))
      (ε := 2 * ((((qSign + 1) * (qSign + 1 + (qSign + 2) * T) : ℕ) : ℝ) / (q : ℝ)))
      (Nat.cast_nonneg _) (by positivity) fun a ha =>
        anon_fresh_salt_diff_le hnq hg qSign O hB ha
    simpa only [anonTagSlots, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
      mul_div_assoc] using hbd
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    have hzero : ∀ (B' : SaltedTRSAnonOnline Salt Issue M G State q 0) (a : Salt)
        (sk : Fin 0 → ZMod q) r seen st,
        saltedTrsAnonPreLoop g false a sk B' r seen st =
          saltedTrsAnonPreLoop g true a sk B' r seen st := fun B' a sk r seen st => by
      rw [saltedTrsAnonPreLoop, saltedTrsAnonPreLoop]
      refine congrArg (B' ⟨a, fun j => sk j • g, st⟩ >>= ·) (funext fun act => ?_)
      cases act with
      | guess => rfl
      | challenge _ j₀ => exact Fin.elim0 j₀
      | sign _ j => exact Fin.elim0 j
    rw [show bfromGame O (saltedTrsAnonExperiment q 0 g false qSign) B =
        bfromGame O (saltedTrsAnonExperiment q 0 g true qSign) B from
      congrArg (bfromGame O · B) (funext fun B' => by
        simp only [saltedTrsAnonExperiment]
        refine congrArg _ (funext fun a => ?_)
        simp only [saltedTrsAnonBody]
        exact congrArg _ (funext fun sk => hzero B' a sk _ _ _)),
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
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h hM ⊢
      nlinarith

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
  simp only [Nat.cast_zero, zero_div, zero_add, mul_zero] at h
  have hM : (0 : ℝ) ≤ ((n * ((qSign + 1) * (T + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h hM ⊢
  nlinarith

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
  have hgeq (real : Bool) : saltedTrsAnonDDHGame q n g qSign T real side O₀ (A.online Fin.elim0) =
      saltedTrsAnonDDHGame q n g qSign T real side
        ⟨O₀.fixed, O₀.card_le.trans (Nat.zero_le P), fun _ => (0, 0)⟩ (A.online Fin.elim0) := by
    by_cases hn : 0 < n
    · simp only [saltedTrsAnonDDHGame, hn, ↓reduceDIte,
        widenEmptyOracle_toPMF (P := P) O₀ (fun _ => (0, 0))]
    · simp [saltedTrsAnonDDHGame, hn]
  rw [hgeq true, hgeq false]
  exact_mod_cast hd _ Fin.elim0 side

end AnonBounds

/-- **Asymptotic `AI-ROM` adaptive distinct-issue signer-anonymity reduction step** at the single
balanced budget `P* k = trsDistBudget (S k) (T_exp k) (Fintype.card (Salt k)) k` where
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
      (by negligible : Negligible fun _ => (0 : ℝ≥0))
      (Filter.Eventually.of_forall fun k hS => by simp [saltTerm, hS])
      (Filter.Eventually.of_forall fun k hS1 => by
        have hS0 : S k ≠ 0 := Nat.one_le_iff_ne_zero.mp hS1
        simp only [saltTerm, P_star, hS0, ↓reduceIte, NNReal.coe_zero, NNReal.coe_div,
          NNReal.coe_natCast, add_zero]
        have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith [show 0 ≤ 2 * Real.log 2 * ((S k : ℝ) + ((k + 1 : ℕ) : ℝ)) * (T_exp k : ℝ) /
          (trsDistBudget (S k) (T_exp k) (Fintype.card (Salt k)) k : ℝ) by positivity,
          show 0 ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) by positivity])
  let rest : ℕ → ℝ≥0 := fun k => (2 * loss k : ℝ≥0) * saltTerm k + base k
  have hrest : Negligible rest := by negligible
  refine negligible_trs_dist (S := S) (T_exp := T_exp)
    (saltCard := fun k => Fintype.card (Salt k)) hT_exp (fun _ => Fintype.card_pos) hSalt hrest
    ?_ ?_
  · filter_upwards [hnq, hg, hA, hDDH] with k hnqk hgk hAk hdk hS0
    simpa only [rest, saltTerm, base, polyQ, loss, hS0, ↓reduceIte, mul_zero, zero_add,
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, mul_one_div] using
      anon_zero_advice_lift hS0 hnqk hgk (qSign k) (A k) hAk hdk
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
