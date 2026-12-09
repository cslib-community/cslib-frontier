/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.SplitHop
public import CslibFrontier.Privacy.DifferentialPrivacy.PairwiseClose
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Privacy.DifferentialPrivacy.PairwiseClose.GuessAny
import CslibFrontier.Probability.Collision
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.IID.Distinct
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.SuppCases

/-!
# The CTR_DRBG next output with leaky key states

This module bounds the bad event of the split world (`Cslib.CtrDrbg.splitWorld`) and so proves
the next-output theorem of the CTR_DRBG key chain in the ideal-cipher model
(`Cslib.CtrDrbg.closeTo_nextOutput`): after `T` requests, an observation of the run and at most
`q` forward or inverse queries to the cipher, the output of request `T` is close to a uniform
block within

`∑_{j=0}^{T} (q · exp (ε j) / |Block|² + δ j) + C(T+1, 2) / |Block|² + 6T / |Block|`,

with no bound on the adversary's running time. For AES-256 (`|Block| = 2¹²⁸`) this is
`∑_j (q·e^{ε_j}/2²⁵⁶ + δ_j) + C(T+1, 2)/2²⁵⁶ + 6T/2¹²⁸`.

The leakage hypothesis is per key: with every other value of the run fixed (all other keys,
every counter block and every output), the law of the observation is `(ε j, δ j)`-pairwise close
(`Cslib.Privacy.PairwiseClose`) as a function of the key `K_j` of state `j` (`Run.setKey`). The
counter blocks are not secret. How many traces see a key, and how much each reveals, enters only
through `ε j` and `δ j`; a concrete trace model discharges the hypothesis separately.

## Proof

In the split world every call of the chain is answered by a fresh uniform block as long as the
flag is down, so the chain phase is a function of a uniform table of answers (`chainOut`). The
flag goes up in the chain phase exactly when the first call of a request finds its key's cache
nonempty, which during the chain phase means that an earlier request used the key, or when two
answers inside one request coincide; the four inputs of a request are distinct
(`Counter.injective`), so no call reads an earlier answer of its own request. Through the
bijection between the table and the keys, counter blocks and outputs of the run, these two
events cost `C(T+1, 2)/|Block|²` (two of the `T + 1` uniform keys coincide) and `6T/|Block|`
(`C(4, 2) = 6` pairs in each of the `T` requests); the challenge request makes one call and
costs nothing more.

After the chain phase the flag goes up only when the adversary queries a key that the chain
used. Up to that query the adversary sees a lazily sampled cipher that does not read the chain's
caches, so the flag's probability is at most that of the adversary, run against a fresh lazy
cipher, querying one of the `T + 1` keys. The queried keys are at most `q` candidates computed from
the view, which in the split world is independent of the uniform keys apart from the
observation, and the guessing theorem for several leaky secrets
(`Cslib.Privacy.PairwiseClose.guess_any_le`) gives `∑ j, (q · exp (ε j) / |Block|² + δ j)`.

The decomposition into these three terms is original packaging; the hop to the split world is
`Cslib.CtrDrbg.closeTo_nextOutput_splitWorld`.

## Main definitions

* `Cslib.CtrDrbg.Run.setKey`: replace the key of one state of a run.

## Main results

* `Cslib.CtrDrbg.toOuterMeasure_splitWorld_bad_le`: the bad event of the split world.
* `Cslib.CtrDrbg.closeTo_nextOutput`: the next output of CTR_DRBG with leaky key states in the
  ideal-cipher model.

## References

* [E. Barker, J. Kelsey, *Recommendation for Random Number Generation Using Deterministic Random
  Bit Generators*, NIST SP 800-90A Rev. 1][BarkerKelsey2015], §10.2.1.2 and §10.2.1.5.1.
-/

public section

namespace Cslib.CtrDrbg

open Cslib.RandomPermutation Cslib.OracleComp Cslib.Probability
open scoped ENNReal

variable {Block O α : Type}

/-- Replace the key of state `j` of a run, keeping every other value of the run. -/
@[expose] def Run.setKey {T : ℕ} (r : Run T Block) (j : Fin (T + 1)) (K : Block × Block) :
    Run T Block :=
  ⟨Function.update r.state j ⟨K, (r.state j).v⟩, r.out⟩

/-! ### Runs from a table of answers -/

/-- The new state from the four answers of a request. -/
private def nextState (a : Fin 4 → Block) : State Block := ⟨(a 1, a 2), a 3⟩

/-- The keys of the run from `s` whose requests are answered by `τ`. -/
private def keysOf {n : ℕ} (s : State Block) (τ : Fin n → Fin 4 → Block) :
    Fin (n + 1) → Block × Block :=
  Fin.cons s.key fun j => (τ j 1, τ j 2)

/-- The counter blocks of the run from `s` whose requests are answered by `τ`. -/
private def countersOf {n : ℕ} (s : State Block) (τ : Fin n → Fin 4 → Block) :
    Fin (n + 1) → Block :=
  Fin.cons s.v fun j => τ j 3

/-- The run with keys `k`, counter blocks `v` and outputs `o`. -/
private def mkRun {n : ℕ} (k : Fin (n + 1) → Block × Block) (v : Fin (n + 1) → Block)
    (o : Fin n → Block) : Run n Block :=
  ⟨fun j => ⟨k j, v j⟩, o⟩

private theorem keysOf_succ {n : ℕ} (s : State Block) (τ : Fin (n + 1) → Fin 4 → Block) :
    keysOf s τ = Fin.cons s.key (keysOf (nextState (τ 0)) (Fin.tail τ)) := by
  funext j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  rfl

private theorem countersOf_succ {n : ℕ} (s : State Block) (τ : Fin (n + 1) → Fin 4 → Block) :
    countersOf s τ = Fin.cons s.v (countersOf (nextState (τ 0)) (Fin.tail τ)) := by
  funext j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  rfl

/-! ### The chain phase of the split world -/

variable [DecidableEq Block]

/-- The output and the state, or nothing once the flag is up. -/
private def killS {β σ : Type} (x : β × (σ × Bool)) : Option (β × σ) :=
  if x.2.2 then none else some (x.1, x.2.1)

/-- The chain claims key `K` and gives it the cache `e`. -/
private def claimKey (st : ChainState Block) (K : Block × Block) (e : Cache Block) :
    ChainState Block :=
  ⟨Function.update st.cache K e, Function.update st.claimed K true⟩

/-- During the chain phase, a key is claimed exactly when its cache is nonempty. -/
private def Inv (st : ChainState Block) : Prop :=
  ∀ K, st.claimed K = !(st.cache K).isEmpty

private theorem Inv.claim {st : ChainState Block} (hst : Inv st) (K : Block × Block)
    {e : Cache Block} (he : e ≠ []) : Inv (claimKey st K e) := by
  intro K'
  rcases eq_or_ne K' K with rfl | hK
  · simpa [claimKey] using he
  · simpa [claimKey, hK] using hst K'

/-- The four cache entries of one request from state `s` with answers `a`. -/
private def entries (c : Counter Block) (s : State Block) (a : Fin 4 → Block) : Cache Block :=
  [(c.next s.v 3, a 3), (c.next s.v 2, a 2), (c.next s.v 1, a 1), (c.next s.v 0, a 0)]

/-- The chain phase of the split world, from the state `st` with the flag down, as a function of
the answers `τ` to its requests: the run and the final state, or nothing once the flag goes up. -/
private def chainOut (c : Counter Block) :
    (n : ℕ) → ChainState Block → State Block → (Fin n → Fin 4 → Block) →
      Option (Run n Block × ChainState Block)
  | 0, st, s, _ => some (⟨fun _ => s, Fin.elim0⟩, st)
  | n + 1, st, s, τ =>
    if st.claimed s.key ∨ ¬Function.Injective (τ 0) then none else
      (chainOut c n (claimKey st s.key (entries c s (τ 0))) (nextState (τ 0)) (Fin.tail τ)).map
        fun p => (⟨Fin.cons (α := fun _ => State Block) s p.1.state,
          Fin.cons (α := fun _ => Block) (τ 0 0) p.1.out⟩, p.2)

/-- A run of the flag-monotone handler from a raised flag keeps it raised. -/
private theorem runWith_flag {ι σ β : Type} {spec : ι → Type}
    {h : (q : ι) → StateT (σ × Bool) PMF (spec q)} (hh : IsFlagMonotone h)
    (P : ProbOracleComp spec β) (st : σ) :
    ∀ x ∈ (ProbOracleComp.runWith h P (st, true)).support, x.2.2 = true := fun x hx =>
  ProbOracleComp.runWith_invariant h FlagBad (fun q s hs a s' h' => hh.absorb q s hs (a, s') h')
    P _ rfl x.1 x.2 hx

/-- The killed law of a sequence: once the flag is up, nothing more matters. -/
private theorem map_killS_bind {ι σ β γ : Type} {spec : ι → Type}
    {h : (q : ι) → StateT (σ × Bool) PMF (spec q)} (hh : IsFlagMonotone h)
    (P : ProbOracleComp spec β) (f : β → ProbOracleComp spec γ) (s : σ × Bool) :
    (ProbOracleComp.runWith h (P >>= f) s).map killS =
      ((ProbOracleComp.runWith h P s).map killS).bind fun o => match o with
        | none => PMF.pure none
        | some (b, st) => (ProbOracleComp.runWith h (f b) (st, false)).map killS := by
  rw [ProbOracleComp.runWith_bind, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun ⟨b, st, z⟩ => ?_)
  cases z
  · rfl
  · exact Cslib.Probability.PMF.map_eq_pure_iff.mpr fun x hx => by
      simp [killS, runWith_flag hh _ st x hx]

variable [Fintype Block] [Nonempty Block]

/-- The interface of the game besides the chain's calls. -/
private abbrev RestSpec (T : ℕ) (Block O : Type) :=
  (fun _ : Run T Block => O × Block) ⊕ₒ IdealCipher.Spec (Block × Block) Block

section Chain

variable (c : Counter Block) {T : ℕ} (L : Run T Block → PMF O)

private theorem runWith_chainCall (i : Fin 4) (s : State Block)
    (σ : ChainState Block × Bool) :
    ProbOracleComp.runWith (splitHandler L) (chainCall (spec := RestSpec T Block O) c i s) σ =
      chainStep forgetfulWithBad ⟨i, s.key, c.next s.v i⟩ σ := by
  rw [chainCall, ProbOracleComp.runWith_query]
  rfl

/-- The first call of a request at a claimed key raises the flag. -/
private theorem map_killS_chainStep_claimed (st : ChainState Block) (K : Block × Block) (x : Block)
    (h : st.cache K ≠ []) :
    (chainStep forgetfulWithBad ⟨0, K, x⟩ (st, false)).map killS = PMF.pure none := by
  refine Cslib.Probability.PMF.map_eq_pure_iff.mpr fun y hy => ?_
  have h' : (st.cache K).isEmpty = false := by simpa using h
  supp_cases hy [chainStep, h'] with ⟨⟨a₀, c₀, b₀⟩, hx, rfl⟩
  have := identicalUntilBad_exactWithBad_forgetfulWithBad.absorb_second _ (_, true) rfl _ hx
  simp_all [killS]

/-- The first call of a request at a fresh key gets a fresh uniform block. -/
private theorem map_killS_chainStep_fresh (st : ChainState Block) (K : Block × Block) (x : Block)
    (h : st.cache K = []) :
    (chainStep forgetfulWithBad ⟨0, K, x⟩ (st, false)).map killS =
      (PMF.uniformOfFintype Block).map fun a => some (a, claimKey st K [(x, a)]) := by
  simp [chainStep, h, forgetfulWithBad, cachedAnswer, freshAnswers, mem_unusedRange_iff,
    invLookup, PMF.map_comp, Function.comp_def, PermQuery.toCacheEntry, killS, claimKey]

/-- A later call of a request, at an input the request has not used, gets a fresh uniform block,
and raises the flag if it repeats an earlier answer. -/
private theorem map_killS_chainStep_later (st : ChainState Block) (K : Block × Block)
    (e : Cache Block) (i : Fin 4) (x : Block) (hi : i ≠ 0) (hx : e.lookup x = none) :
    (chainStep forgetfulWithBad ⟨i, K, x⟩ (claimKey st K e, false)).map killS =
      (PMF.uniformOfFintype Block).map fun a =>
        if invLookup e a = none then some (a, claimKey st K ((x, a) :: e)) else none := by
  simp only [chainStep, claimKey, Function.update_self, forgetfulWithBad, cachedAnswer, hx,
    PMF.map_comp, Function.comp_def, killS]
  congr 1
  funext a
  by_cases ha : invLookup e a = none <;>
    simp [ha, hi, freshAnswers, mem_unusedRange_iff, PermQuery.toCacheEntry]

omit [DecidableEq Block] in
/-- Four independent uniform draws. -/
private theorem map_uniform_fin_four {β : Type} (F : (Fin 4 → Block) → β) :
    (PMF.uniformOfFintype (Fin 4 → Block)).map F =
      (PMF.uniformOfFintype Block).bind fun a₀ => (PMF.uniformOfFintype Block).bind fun a₁ =>
        (PMF.uniformOfFintype Block).bind fun a₂ => (PMF.uniformOfFintype Block).bind fun a₃ =>
          PMF.pure (F ![a₀, a₁, a₂, a₃]) := by
  rw [← Cslib.Probability.PMF.bind_uniformOfFintype_fin_four, PMF.map]
  congr 1
  funext f
  exact congrArg (fun g => PMF.pure (F g)) (by funext i; fin_cases i <;> rfl)

/-- One request at an unclaimed key with an empty cache: four independent uniform answers, and the
flag goes up when two of them coincide. -/
private theorem map_killS_stepProg_fresh (s : State Block) (st : ChainState Block)
    (hK : st.claimed s.key = false) (hemp : st.cache s.key = []) :
    (ProbOracleComp.runWith (splitHandler L) (stepProg (spec := RestSpec T Block O) c s)
        (st, false)).map killS =
      (PMF.uniformOfFintype (Fin 4 → Block)).map fun a =>
        if st.claimed s.key ∨ ¬Function.Injective a then none
        else some ((a 0, nextState a), claimKey st s.key (entries c s a)) := by
  have hmono := isFlagMonotone_splitHandler (O := O) L
  have hx (i j : Fin 4) (h : i ≠ j) : c.next s.v i ≠ c.next s.v j := (c.injective s.v).ne h
  rw [map_uniform_fin_four]
  simp only [stepProg]
  rw [map_killS_bind hmono, runWith_chainCall, map_killS_chainStep_fresh _ _ _ hemp,
    PMF.bind_map]
  refine congrArg _ (funext fun a₀ => ?_)
  simp only [Function.comp_apply]
  rw [map_killS_bind hmono, runWith_chainCall, map_killS_chainStep_later _ _ _ 1 _ (by decide)
    (by simp [hx 1 0 (by decide)]), PMF.bind_map]
  refine congrArg _ (funext fun a₁ => ?_)
  by_cases h₁ : a₁ = a₀
  · subst h₁
    have hni (a₂ a₃ : Block) : ¬Function.Injective ![a₁, a₁, a₂, a₃] := fun h =>
      absurd (@h 1 0 rfl) (by decide)
    simp [invLookup_cons, hni, PMF.bind_const]
  have hl₁ : invLookup [(c.next s.v 0, a₀)] a₁ = none := by
    simp [invLookup_eq_none_iff, Ne.symm h₁]
  simp only [Function.comp_apply, hl₁, ↓reduceIte]
  rw [map_killS_bind hmono, runWith_chainCall, map_killS_chainStep_later _ _ _ 2 _ (by decide)
    (by simp [hx 2 1 (by decide), hx 2 0 (by decide)]), PMF.bind_map]
  refine congrArg _ (funext fun a₂ => ?_)
  by_cases h₂ : a₂ = a₁ ∨ a₂ = a₀
  · have hni (a₃ : Block) : ¬Function.Injective ![a₀, a₁, a₂, a₃] := fun h => by
      rcases h₂ with rfl | rfl
      · exact absurd (@h 2 1 rfl) (by decide)
      · exact absurd (@h 2 0 rfl) (by decide)
    have hl : invLookup [(c.next s.v 1, a₁), (c.next s.v 0, a₀)] a₂ ≠ none := by
      rw [Ne, invLookup_eq_none_iff]
      rcases h₂ with rfl | rfl <;> simp
    simp [hl, hni, PMF.bind_const]
  have hl₂ : invLookup [(c.next s.v 1, a₁), (c.next s.v 0, a₀)] a₂ = none := by
    simp only [not_or] at h₂
    simp [invLookup_eq_none_iff, Ne.symm h₂.1, Ne.symm h₂.2]
  simp only [Function.comp_apply, hl₂, ↓reduceIte]
  rw [map_killS_bind hmono, runWith_chainCall, map_killS_chainStep_later _ _ _ 3 _ (by decide)
    (by simp [hx 3 2 (by decide), hx 3 1 (by decide), hx 3 0 (by decide)]), PMF.bind_map]
  refine congrArg _ (funext fun a₃ => ?_)
  by_cases h₃ : a₃ = a₂ ∨ a₃ = a₁ ∨ a₃ = a₀
  · have hni : ¬Function.Injective ![a₀, a₁, a₂, a₃] := fun h => by
      rcases h₃ with rfl | rfl | rfl
      · exact absurd (@h 3 2 rfl) (by decide)
      · exact absurd (@h 3 1 rfl) (by decide)
      · exact absurd (@h 3 0 rfl) (by decide)
    have hl : invLookup [(c.next s.v 2, a₂), (c.next s.v 1, a₁), (c.next s.v 0, a₀)] a₃ ≠
        none := by
      rw [Ne, invLookup_eq_none_iff]
      rcases h₃ with rfl | rfl | rfl <;> simp
    simp [hl, hni]
  simp only [not_or] at h₂ h₃
  have hl₃ : invLookup [(c.next s.v 2, a₂), (c.next s.v 1, a₁), (c.next s.v 0, a₀)] a₃ =
      none := by
    simp [invLookup_eq_none_iff, Ne.symm h₃.1, Ne.symm h₃.2.1, Ne.symm h₃.2.2]
  have hinj : Function.Injective ![a₀, a₁, a₂, a₃] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  simp [hl₃, hinj, hK, killS, entries, nextState]

/-- The chain's run of one request in the split world: four independent uniform answers, and the
flag goes up when the key is claimed or two answers coincide. -/
private theorem map_killS_stepProg (s : State Block) (st : ChainState Block) (hst : Inv st) :
    (ProbOracleComp.runWith (splitHandler L) (stepProg (spec := RestSpec T Block O) c s)
        (st, false)).map killS =
      (PMF.uniformOfFintype (Fin 4 → Block)).map fun a =>
        if st.claimed s.key ∨ ¬Function.Injective a then none
        else some ((a 0, nextState a), claimKey st s.key (entries c s a)) := by
  have hmono := isFlagMonotone_splitHandler (O := O) L
  by_cases hK : st.claimed s.key = true
  · have hne : st.cache s.key ≠ [] := by
      have := hst s.key
      rw [hK] at this
      intro h
      simp [h] at this
    simp only [stepProg]
    rw [map_killS_bind hmono, runWith_chainCall, map_killS_chainStep_claimed _ _ _ hne,
      PMF.pure_bind]
    exact (Cslib.Probability.PMF.map_eq_pure_iff.mpr fun a _ => by simp [hK]).symm
  · have hemp : st.cache s.key = [] := by
      have := hst s.key
      simp only [Bool.not_eq_true] at hK
      rw [hK] at this
      simpa using this
    exact map_killS_stepProg_fresh c L s st (by simpa using hK) hemp

/-- A uniform tuple is a uniform first entry followed by a uniform tuple. -/
private theorem uniform_fin_succ {X : Type} [Fintype X] [Nonempty X] (n : ℕ) :
    PMF.uniformOfFintype (Fin (n + 1) → X) =
      (PMF.uniformOfFintype X).bind fun a =>
        (PMF.uniformOfFintype (Fin n → X)).map (Fin.cons a) := by
  rw [← Cslib.Probability.PMF.iid_uniformOfFintype, ← Cslib.Probability.PMF.iid_uniformOfFintype]
  rfl

/-- The chain phase of the split world, from a state with the flag down, is `chainOut` of
independent uniform answers. -/
private theorem map_killS_chainProg (n : ℕ) (s : State Block) (st : ChainState Block)
    (hst : Inv st) :
    (ProbOracleComp.runWith (splitHandler L) (chainProg (spec := RestSpec T Block O) c n s)
        (st, false)).map killS =
      (PMF.uniformOfFintype (Fin n → Fin 4 → Block)).map (chainOut c n st s) := by
  induction n generalizing s st with
  | zero =>
    rw [chainProg, ProbOracleComp.runWith_pure, PMF.pure_map]
    exact (Cslib.Probability.PMF.map_eq_pure_iff.mpr fun _ _ => rfl).symm
  | succ n ih =>
    have hmono := isFlagMonotone_splitHandler (O := O) L
    rw [chainProg, map_killS_bind hmono, map_killS_stepProg c L s st hst, PMF.bind_map,
      uniform_fin_succ (X := Fin 4 → Block) n, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    by_cases hb : st.claimed s.key = true ∨ ¬Function.Injective a
    · simp only [Function.comp_apply, hb, ↓reduceIte, PMF.map_comp]
      exact (Cslib.Probability.PMF.map_eq_pure_iff.mpr fun τ _ => by
        simp [chainOut, hb]).symm
    · simp only [Function.comp_apply, hb, ↓reduceIte, PMF.map_comp]
      rw [map_killS_bind hmono, ih _ _ (hst.claim _ (by simp [entries])), PMF.bind_map, PMF.map]
      refine congrArg _ (funext fun τ => ?_)
      simp only [Function.comp_apply, chainOut, Fin.cons_zero, Fin.tail_cons, hb, ↓reduceIte]
      cases chainOut c n _ _ τ <;> simp [killS]

end Chain

/-! ### What the chain phase produces -/

omit [Fintype Block] [Nonempty Block] in
/-- With the flag down, the chain phase produces the run of the table, a state in which a key is
claimed exactly when its cache is nonempty, and the claimed keys are the old ones and the keys of
the requests. -/
private theorem chainOut_eq_some (c : Counter Block) {n : ℕ} {st : ChainState Block}
    {s : State Block} {τ : Fin n → Fin 4 → Block} {p : Run n Block × ChainState Block}
    (hst : Inv st) (h : chainOut c n st s τ = some p) :
    p.1 = mkRun (keysOf s τ) (countersOf s τ) (fun j => τ j 0) ∧ Inv p.2 ∧
      ∀ K, p.2.claimed K = true ↔ st.claimed K = true ∨ ∃ j : Fin n, keysOf s τ j.castSucc = K := by
  induction n generalizing st s with
  | zero =>
    obtain rfl := (Option.some.inj h).symm
    refine ⟨?_, hst, fun K => by simp⟩
    simp only [mkRun]
    congr 1
    · funext j
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      rfl
    · funext j
      exact j.elim0
  | succ n ih =>
    simp only [chainOut] at h
    split_ifs at h with hb
    obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, h2, h3⟩ := ih (hst.claim _ (by simp [entries])) hp'
    refine ⟨?_, h2, fun K => ?_⟩
    · rw [h1, keysOf_succ, countersOf_succ]
      simp only [mkRun]
      congr 1
      · funext j
        exact Fin.cases rfl (fun _ => rfl) j
      · funext j
        exact Fin.cases rfl (fun _ => rfl) j
    · rw [h3, keysOf_succ, Fin.exists_fin_succ]
      simp only [← Fin.succ_castSucc, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero]
      by_cases hK : K = s.key
      · subst hK
        simp [claimKey]
      · simp [claimKey, hK, Ne.symm hK]

omit [Fintype Block] [Nonempty Block] in
/-- When the flag goes up in the chain phase, a request's key was claimed before, two keys of the
run coincide, or two answers of one request coincide. -/
private theorem chainOut_eq_none (c : Counter Block) {n : ℕ} {st : ChainState Block}
    {s : State Block} {τ : Fin n → Fin 4 → Block} (h : chainOut c n st s τ = none) :
    (∃ j : Fin n, st.claimed (keysOf s τ j.castSucc) = true) ∨
      ¬Function.Injective (keysOf s τ) ∨ ∃ j, ¬Function.Injective (τ j) := by
  induction n generalizing st s with
  | zero => simp [chainOut] at h
  | succ n ih =>
    simp only [chainOut] at h
    split_ifs at h with hb
    · rcases hb with hb | hb
      · exact Or.inl ⟨0, hb⟩
      · exact Or.inr (Or.inr ⟨0, hb⟩)
    · rcases ih (Option.map_eq_none_iff.mp h) with ⟨j, hj⟩ | hj | ⟨j, hj⟩
      · by_cases hK : keysOf (nextState (τ 0)) (Fin.tail τ) j.castSucc = s.key
        · refine Or.inr (Or.inl fun hinj => Fin.succ_ne_zero j.castSucc (hinj ?_))
          rw [keysOf_succ, Fin.cons_succ, Fin.cons_zero, hK]
        · refine Or.inl ⟨j.succ, ?_⟩
          simpa [claimKey, hK, keysOf_succ, ← Fin.succ_castSucc] using hj
      · rw [keysOf_succ, Fin.cons_injective_iff]
        exact Or.inr (Or.inl fun h => hj h.2)
      · exact Or.inr (Or.inr ⟨j.succ, hj⟩)

/-! ### The adversary's phase -/

/-- The keys whose cache is nonempty. -/
private noncomputable def touched (m : Block × Block → Cache Block) : Finset (Block × Block) :=
  Finset.univ.filter fun K => m K ≠ []

/-- The keys that an adversary queries, run against a lazily sampled ideal cipher. -/
private noncomputable def cands {β : Type}
    (P : ProbOracleComp (IdealCipher.Spec (Block × Block) Block) β) :
    PMF (Finset (Block × Block)) :=
  (ProbOracleComp.runWith IdealCipher.answer P fun _ => []).map fun x => touched x.2

omit [Fintype Block] [Nonempty Block] in
private theorem ne_nil_of_mem_support_answer {pq : PermQuery Block} {cache : Cache Block}
    {a : Block} {c' : Cache Block} [Fintype Block] [Nonempty Block]
    (h : (a, c') ∈ (RandomPermutation.answer pq cache).support) : c' ≠ [] := by
  rintro rfl
  cases pq with
  | forward x =>
    cases hl : cache.lookup x with
    | some y =>
      simp only [RandomPermutation.answer, hl, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp at hl
    | none =>
      simp only [RandomPermutation.answer, hl] at h
      split_ifs at h <;> simp at h
  | inverse y =>
    cases hl : invLookup cache y with
    | some x =>
      simp only [RandomPermutation.answer, hl, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp at hl
    | none =>
      simp only [RandomPermutation.answer, hl] at h
      split_ifs at h <;> simp at h

/-- A query of the lazy ideal cipher leaves its key's cache nonempty and changes no other. -/
private theorem mem_support_idealCipher_answer {q : IdealCipher.Query (Block × Block) Block}
    {m m' : Block × Block → Cache Block} {a : Block}
    (h : (a, m') ∈ (IdealCipher.answer q m).support) :
    m' q.1 ≠ [] ∧ ∀ K, K ≠ q.1 → m' K = m K := by
  supp_cases h [IdealCipher.answer] with ⟨⟨b, c'⟩, hc, rfl, rfl⟩
  exact ⟨by simpa using ne_nil_of_mem_support_answer hc, fun K hK => by simp [hK]⟩

/-- An adversary making at most `q` queries touches at most `q` keys. -/
private theorem card_le_of_mem_support_cands {β : Type}
    {P : ProbOracleComp (IdealCipher.Spec (Block × Block) Block) β} {n : ℕ}
    (hP : P.IsQueryBounded n) {C : Finset (Block × Block)} (hC : C ∈ (cands P).support) :
    C.card ≤ n := by
  obtain ⟨⟨b, m⟩, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hC
  simpa [touched] using ProbOracleComp.IsCostBounded.measure_runWith_le hP IdealCipher.answer
    (fun m => (touched m).card) (fun q m a m' h => by
      obtain ⟨-, hm'⟩ := mem_support_idealCipher_answer h
      refine (Finset.card_le_card fun K hK => ?_).trans (Finset.card_insert_le q.1 _)
      by_cases hK' : K = q.1
      · simp [hK']
      · exact Finset.mem_insert_of_mem (by simpa [touched, hm' K hK'] using hK)) hm

/-- The adversary's answers at the chain's keys raise the flag in both the split world and the
shared lazy cipher; elsewhere they are the same. -/
private theorem identicalUntilBad_splitAdvStep_advStep :
    ProbOracleComp.IdenticalUntilBad (splitAdvStep (Block := Block)) advStep FlagBad := by
  refine ProbOracleComp.IdenticalUntilBad.of_flag ?_ ?_ fun q st a st' => ?_
  · intro q st x hx
    by_cases hK : st.claimed q.1
    · simp only [splitAdvStep, hK, ↓reduceIte] at hx
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      rfl
    · simp only [splitAdvStep, hK, Bool.false_eq_true, ↓reduceIte, advStep] at hx
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      rfl
  · intro q st x hx
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    simp
  · simp only [splitAdvStep]
    split_ifs with hK
    · simp [advStep, hK, PMF.map_apply]
    · rfl

/-- **The adversary's hits.** From a state of the chain phase with the flag down, the adversary
raises the flag in the split world at most as often as it queries a claimed key against a fresh
lazy cipher. -/
private theorem toOuterMeasure_bad_splitAdvStep_le {β : Type}
    (P : ProbOracleComp (IdealCipher.Spec (Block × Block) Block) β) (st : ChainState Block)
    (hst : Inv st) :
    (ProbOracleComp.runWith splitAdvStep P (st, false)).toOuterMeasure {x | FlagBad x.2} ≤
      (cands P).toOuterMeasure {C | ∃ K ∈ C, st.claimed K = true} := by
  have hmask : mask (st, false) = (⟨fun _ => [], st.claimed⟩, false) := by
    simp only [mask, Prod.mk.injEq, ChainState.mk.injEq, and_true]
    funext K
    have := hst K
    split_ifs with h
    · rfl
    · simpa [h] using this
  have h₁ := ProbOracleComp.runWith_map_state splitAdvStep splitAdvStep mask
    splitAdvStep_map_mask P (st, false)
  set s₀ : ChainState Block × Bool := (⟨fun _ => [], st.claimed⟩, false)
  have h₂ : (ProbOracleComp.runWith splitAdvStep P (st, false)).toOuterMeasure
      {x | FlagBad x.2} = (ProbOracleComp.runWith splitAdvStep P s₀).toOuterMeasure
        {x | FlagBad x.2} := by
    rw [← hmask, ← h₁, PMF.toOuterMeasure_map_apply]
    rfl
  rw [h₂, identicalUntilBad_splitAdvStep_advStep.bad_eq]
  have hinv (x) (hx : x ∈ (ProbOracleComp.runWith advStep P s₀).support) :
      x.2.2 = true → ∃ K, st.claimed K = true ∧ x.2.1.cache K ≠ [] := by
    refine (ProbOracleComp.runWith_invariant advStep
      (fun s : ChainState Block × Bool => s.1.claimed = st.claimed ∧
        (s.2 = true → ∃ K, st.claimed K = true ∧ s.1.cache K ≠ []))
      ?_ P s₀ ⟨rfl, by simp [s₀]⟩ x.1 x.2 hx).2
    rintro q ⟨st', b⟩ ⟨hcl, hb⟩ a ⟨st'', b''⟩ h
    supp_cases h [advStep] with ⟨⟨a₀, m⟩, hm, rfl, rfl, rfl⟩
    obtain ⟨hq, hother⟩ := mem_support_idealCipher_answer hm
    refine ⟨hcl, fun hb' => ?_⟩
    rcases Bool.or_eq_true_iff.mp hb' with hb' | hb'
    · obtain ⟨K, hK, hne⟩ := hb hb'
      by_cases hKq : K = q.1
      · exact ⟨q.1, hKq ▸ hK, hq⟩
      · exact ⟨K, hK, by simpa [hother K hKq] using hne⟩
    · exact ⟨q.1, hcl ▸ hb', hq⟩
  have hmap := ProbOracleComp.runWith_map_state advStep IdealCipher.answer
    (fun s : ChainState Block × Bool => s.1.cache)
    (fun q s => by
      simp only [advStep, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _) P s₀
  calc _ ≤ (ProbOracleComp.runWith advStep P s₀).toOuterMeasure
        ((fun (a, s') => (a, s'.1.cache)) ⁻¹'
          {y : β × (Block × Block → Cache Block) | ∃ K ∈ touched y.2, st.claimed K = true}) :=
        PMF.toOuterMeasure_mono _ fun x ⟨hx, hs⟩ => by
          obtain ⟨K, hK, hne⟩ := hinv x hs hx
          exact ⟨K, by simpa [touched] using hne, hK⟩
    _ = _ := by
        rw [← PMF.toOuterMeasure_map_apply, hmap, cands, PMF.toOuterMeasure_map_apply]
        rfl

/-! ### Counting in the table of answers -/

omit [DecidableEq Block] [Fintype Block] [Nonempty Block] in
/-- The table of answers and initial state, as the keys, counter blocks and outputs of the run. -/
private def tableEquiv (T : ℕ) :
    State Block × (Fin T → Fin 4 → Block) ≃
      (Fin (T + 1) → Block × Block) × ((Fin (T + 1) → Block) × (Fin T → Block)) where
  toFun z := (keysOf z.1 z.2, countersOf z.1 z.2, fun j => z.2 j 0)
  invFun x := (⟨x.1 0, x.2.1 0⟩, fun j => ![x.2.2 j, (x.1 j.succ).1, (x.1 j.succ).2, x.2.1 j.succ])
  left_inv z := by
    refine Prod.ext rfl (funext fun j => funext fun i => ?_)
    fin_cases i <;> rfl
  right_inv x := by
    refine Prod.ext (funext fun j => Fin.cases rfl (fun _ => rfl) j)
      (Prod.ext (funext fun j => Fin.cases rfl (fun _ => rfl) j) rfl)

/-- A coordinate of a uniform function is uniform. -/
private theorem uniform_map_eval {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
    [Nonempty X] (j : ι) :
    (PMF.uniformOfFintype (ι → X)).map (fun f => f j) = PMF.uniformOfFintype X := by
  rw [PMF.map, Cslib.Probability.PMF.bind_uniformOfFintype_update j]
  simp [PMF.bind_const, PMF.bind_pure]

/-- Birthday bound for a uniform tuple. -/
private theorem uniform_not_injective_le {X : Type} [Fintype X] [Nonempty X] (k : ℕ) :
    (PMF.uniformOfFintype (Fin k → X)).toOuterMeasure {x | ¬Function.Injective x} ≤
      k.choose 2 / Fintype.card X := by
  have h := Cslib.Probability.PMF.iid_not_injective_le (PMF.uniformOfFintype X) k
  rw [Cslib.Probability.PMF.iid_uniformOfFintype,
    Cslib.Probability.PMF.collisionProbability_uniform] at h
  rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast,
    div_eq_mul_inv]

omit [DecidableEq Block] in
/-- **The chain's own bad events.** For a uniform initial state and uniform answers, two of the
`T + 1` keys coincide with probability at most `C(T+1, 2)/|Block|²`, and two answers of one of the
`T` requests coincide with probability at most `6T/|Block|`. -/
private theorem toOuterMeasure_chainBad_le (T : ℕ) :
    (PMF.uniformOfFintype (State Block × (Fin T → Fin 4 → Block))).toOuterMeasure
        {z | ¬Function.Injective (keysOf z.1 z.2) ∨ ∃ j, ¬Function.Injective (z.2 j)} ≤
      (T + 1).choose 2 / (Fintype.card Block : ℝ≥0∞) ^ 2 + 6 * T / Fintype.card Block := by
  rw [Set.ofPred_or]
  refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ ?_)
  · have h := uniform_not_injective_le (X := Block × Block) (T + 1)
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod_map_fst (β := (Fin (T + 1) → Block) ×
        (Fin T → Block)), ← Cslib.Probability.PMF.uniformOfFintype_map_equiv (tableEquiv T),
      PMF.map_comp, PMF.toOuterMeasure_map_apply, Fintype.card_prod, Nat.cast_mul, ← sq] at h
    exact h
  · have hset : {z : State Block × (Fin T → Fin 4 → Block) | ∃ j, ¬Function.Injective (z.2 j)} =
        ⋃ j, {z | ¬Function.Injective (z.2 j)} := by
      ext; simp
    rw [hset]
    refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_
    have hj (j : Fin T) := uniform_not_injective_le (X := Block) 4
    have h6 : (Nat.choose 4 2 : ℝ≥0∞) = 6 := by norm_num [Nat.choose]
    calc ∑ j, (PMF.uniformOfFintype (State Block × (Fin T → Fin 4 → Block))).toOuterMeasure
          {z | ¬Function.Injective (z.2 j)}
        ≤ ∑ _j : Fin T, 6 / (Fintype.card Block : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := hj j
          rw [← uniform_map_eval j, ← Cslib.Probability.PMF.uniformOfFintype_prod_map_snd
              (α := State Block), PMF.map_comp, PMF.toOuterMeasure_map_apply, h6] at this
          exact this
      _ = 6 * T / Fintype.card Block := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
            mul_comm]

/-! ### The game in the split world -/

section Game

variable (c : Counter Block) {T : ℕ} (L : Run T Block → PMF O)
  (A : View T Block O → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)

/-- The game after the challenge call: the observation, then the adversary on the challenge `y`. -/
private def restProg (r : Run T Block) (y : Block) : ProbOracleComp (GameSpec T Block O) α := do
  let e : O × Block ← ProbOracleComp.query (spec := GameSpec T Block O) (.inr (.inl r))
  ProbOracleComp.simulate
    (fun q => ProbOracleComp.query (spec := GameSpec T Block O) (.inr (.inr q))) (A (r.view e.1) y)

omit [DecidableEq Block] [Fintype Block] [Nonempty Block] in
private theorem game_true (s₀ : State Block) :
    game c T A true s₀ =
      chainProg c T s₀ >>= fun r => chainCall c 0 r.last >>= fun y => restProg A r y :=
  rfl

/-- After the challenge, the split world raises the flag at most as often as the adversary queries
a claimed key against a fresh lazy cipher. -/
private theorem toOuterMeasure_bad_restProg_le (r : Run T Block) (y : Block)
    (st : ChainState Block) (hst : Inv st) :
    (ProbOracleComp.runWith (splitHandler L) (restProg A r y) (st, false)).toOuterMeasure
        {x | FlagBad x.2} ≤
      ((L r).bind fun o => cands (A (r.view o) y)).toOuterMeasure
        {C | ∃ K ∈ C, st.claimed K = true} := by
  rw [restProg, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  simp only [show splitHandler L (.inr (.inl r)) (st, false) = (leakDist L r).map (·, (st, false))
    from rfl, PMF.bind_map, Function.comp_def, runWith_splitHandler_simulate, leakDist,
    PMF.bind_bind, PMF.bind_const, PMF.toOuterMeasure_bind_apply]
  exact tsum_le_tsum fun o =>
    mul_le_mul_of_nonneg_left (toOuterMeasure_bad_splitAdvStep_le _ st hst) zero_le

/-- From the end of the chain phase with the flag down and the challenge key unclaimed, the rest of
the game raises the flag at most as often as the adversary queries a key of the run. -/
private theorem toOuterMeasure_none_challenge_le (r : Run T Block) (st : ChainState Block)
    (hst : Inv st) (hK : st.claimed r.last.key = false) :
    ((ProbOracleComp.runWith (splitHandler L)
        (chainCall c 0 r.last >>= fun y => restProg A r y) (st, false)).map killS).toOuterMeasure
        {none} ≤
      ((PMF.uniformOfFintype Block).bind fun y => (L r).bind fun o =>
        cands (A (r.view o) y)).toOuterMeasure
          {C | ∃ K ∈ C, st.claimed K = true ∨ K = r.last.key} := by
  have hemp : st.cache r.last.key = [] := by simpa [hK] using (hst r.last.key).symm
  rw [map_killS_bind (isFlagMonotone_splitHandler L), runWith_chainCall,
    map_killS_chainStep_fresh _ _ _ hemp, PMF.bind_map, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun y => mul_le_mul_of_nonneg_left ?_ zero_le
  simp only [Function.comp_apply, PMF.toOuterMeasure_map_apply]
  refine le_of_eq_of_le ?_ ((toOuterMeasure_bad_restProg_le L A r y
    (claimKey st r.last.key [(c.next r.last.v 0, y)])
    (hst.claim _ (List.cons_ne_nil _ _))).trans_eq ?_)
  · congr 1
    ext x
    simp [killS]
  · congr 1
    ext C
    refine exists_congr fun K => and_congr_right fun _ => ?_
    by_cases h : K = r.last.key <;> simp [claimKey, h]

end Game

/-! ### The bound -/

omit [DecidableEq Block] [Fintype Block] [Nonempty Block] in
private theorem mkRun_setKey {n : ℕ} (k : Fin (n + 1) → Block × Block) (v : Fin (n + 1) → Block)
    (o : Fin n → Block) (j : Fin (n + 1)) (K : Block × Block) :
    (mkRun k v o).setKey j K = mkRun (Function.update k j K) v o := by
  simp only [Run.setKey, mkRun, Run.mk.injEq, and_true]
  funext j'
  by_cases h : j' = j
  · subst h
    simp
  · simp [h]

section Main

variable (c : Counter Block) {T : ℕ} (L : Run T Block → PMF O)
  (A : View T Block O → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)

/-- The bad event of the split world, through the chain phase as a function of the table. -/
private theorem splitWorld_bad_eq :
    (splitWorld c T L A true).toOuterMeasure {x | FlagBad x.2} =
      ((PMF.uniformOfFintype (State Block × (Fin T → Fin 4 → Block))).bind fun z =>
        match chainOut c T ChainState.init.1 z.1 z.2 with
        | none => PMF.pure none
        | some p => (ProbOracleComp.runWith (splitHandler L)
            (chainCall c 0 p.1.last >>= fun y => restProg A p.1 y) (p.2, false)).map killS
        ).toOuterMeasure {none} := by
  have hpre : {x : α × (ChainState Block × Bool) | FlagBad x.2} = killS ⁻¹' {none} := by
    ext x
    simp [killS]
  rw [splitWorld, hpre, ← PMF.toOuterMeasure_map_apply, PMF.map_bind,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine congrArg (fun μ => PMF.toOuterMeasure μ {none})
    (congrArg (PMF.bind _) (funext fun s₀ => ?_))
  rw [PMF.bind_map, game_true, map_killS_bind (isFlagMonotone_splitHandler L),
    map_killS_chainProg c L T s₀ _ (fun _ => rfl), PMF.bind_map]
  refine congrArg _ (funext fun τ => ?_)
  simp only [Function.comp_apply]
  cases chainOut c T _ s₀ τ <;> rfl

/-- The adversary's queried keys, paired with the keys of the run, for the keys `x.1`, counter
blocks `x.2.1` and outputs `x.2.2`, and a uniform challenge. -/
private noncomputable def hitLaw
    (x : (Fin (T + 1) → Block × Block) × ((Fin (T + 1) → Block) × (Fin T → Block))) :
    PMF ((Fin (T + 1) → Block × Block) × Finset (Block × Block)) :=
  (PMF.uniformOfFintype Block).bind fun y => (L (mkRun x.1 x.2.1 x.2.2)).bind fun o =>
    (cands (A ⟨x.2.1, x.2.2, o⟩ y)).map fun C => (x.1, C)

/-- For a table with distinct keys and distinct answers inside each request, the split world
raises the flag at most as often as the adversary queries a key of the run. -/
private theorem toOuterMeasure_none_le_hitLaw (s₀ : State Block) (τ : Fin T → Fin 4 → Block)
    (hk : Function.Injective (keysOf s₀ τ)) (hτ : ∀ j, Function.Injective (τ j)) :
    (match chainOut c T ChainState.init.1 s₀ τ with
      | none => PMF.pure none
      | some p => (ProbOracleComp.runWith (splitHandler L)
          (chainCall c 0 p.1.last >>= fun y => restProg A p.1 y) (p.2, false)).map killS
      ).toOuterMeasure {none} ≤
      (hitLaw L A (tableEquiv T (s₀, τ))).toOuterMeasure {x | ∃ j, x.1 j ∈ x.2} := by
  cases hco : chainOut c T ChainState.init.1 s₀ τ with
  | none =>
    rcases chainOut_eq_none c hco with ⟨j, hj⟩ | h | ⟨j, hj⟩
    · simp at hj
    · exact absurd hk h
    · exact absurd (hτ j) hj
  | some p =>
    obtain ⟨h1, h2, h3⟩ := chainOut_eq_some c (fun _ => rfl) hco
    have hkey : p.1.last.key = keysOf s₀ τ (Fin.last T) := by rw [h1]; rfl
    have hlast : p.2.claimed p.1.last.key = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨j, hj⟩ := ((h3 _).mp h).resolve_left (by simp)
      rw [hkey] at hj
      exact (Fin.castSucc_lt_last j).ne (hk hj)
    refine (toOuterMeasure_none_challenge_le c L A p.1 p.2 h2 hlast).trans_eq ?_
    have hev : {C : Finset (Block × Block) | ∃ K ∈ C, p.2.claimed K = true ∨ K = p.1.last.key} =
        {C | ∃ j, keysOf s₀ τ j ∈ C} := by
      ext C
      simp only [Set.mem_ofPred_eq, h3, hkey]
      constructor
      · rintro ⟨K, hK, (h | ⟨j, rfl⟩) | rfl⟩
        · simp at h
        · exact ⟨_, hK⟩
        · exact ⟨_, hK⟩
      · rintro ⟨j, hj⟩
        refine ⟨_, hj, ?_⟩
        induction j using Fin.lastCases with
        | last => exact Or.inr rfl
        | cast i => exact Or.inl (Or.inr ⟨i, rfl⟩)
    rw [hev, h1]
    simp only [hitLaw, tableEquiv, Equiv.coe_fn_mk, ← PMF.map_bind, PMF.toOuterMeasure_map_apply]
    rfl

/-- **The bad event of the split world.** For an adversary making at most `q` cipher queries and
leakage that is `(ε j, δ j)`-pairwise close in each key `K_j`, the flag of the split world goes up
with probability at most `∑ j, (q · exp (ε j)/|Block|² + δ j) + C(T+1, 2)/|Block|² + 6T/|Block|`:
an adversary's hit on one of the `T + 1` keys, a repeated key, or two equal answers inside one
request. -/
theorem toOuterMeasure_splitWorld_bad_le [MeasurableSpace O] [DiscreteMeasurableSpace O] {q : ℕ}
    (hA : ∀ v ch, (A v ch).IsQueryBounded q) {ε : Fin (T + 1) → ℝ} {δ : Fin (T + 1) → ℝ≥0∞}
    (hL : ∀ j (r : Run T Block),
      Privacy.PairwiseClose (fun K => (L (r.setKey j K)).toMeasure) (ε j) (δ j)) :
    (splitWorld c T L A true).toOuterMeasure {x | FlagBad x.2} ≤
      ∑ j, (q * ENNReal.ofReal (Real.exp (ε j)) / (Fintype.card Block : ℝ≥0∞) ^ 2 + δ j) +
        (T + 1).choose 2 / (Fintype.card Block : ℝ≥0∞) ^ 2 + 6 * T / Fintype.card Block := by
  rw [splitWorld_bad_eq c L A, add_assoc]
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add_of_le _ _
    (fun z => hitLaw L A (tableEquiv T z)) {none} {x | ∃ j, x.1 j ∈ x.2}
    {z | ¬Function.Injective (keysOf z.1 z.2) ∨ ∃ j, ¬Function.Injective (z.2 j)} 0
    fun z _ hz => ?_).trans ?_
  · simp only [Set.mem_ofPred_eq, not_or, not_exists, not_not] at hz
    simpa using toOuterMeasure_none_le_hitLaw c L A z.1 z.2 hz.1 hz.2
  rw [add_zero]
  refine add_le_add ?_ (toOuterMeasure_chainBad_le T)
  have hg := Privacy.PairwiseClose.guess_any_le (ι := Fin (T + 1)) (S := Block × Block)
    ((PMF.uniformOfFintype ((Fin (T + 1) → Block) × (Fin T → Block))).bind fun w =>
      (PMF.uniformOfFintype Block).map fun y => (w, y))
    (fun k w => L (mkRun k w.1.1 w.1.2))
    (fun j k w => by simpa only [mkRun_setKey] using hL j (mkRun k w.1.1 w.1.2))
    (fun o w => cands (A ⟨w.1.1, w.1.2, o⟩ w.2))
    (fun o w C hC => card_le_of_mem_support_cands (hA _ _) hC)
  rw [Fintype.card_prod, Nat.cast_mul, ← sq] at hg
  refine le_of_eq_of_le ?_ hg
  rw [show (fun z => hitLaw L A (tableEquiv T z)) = hitLaw L A ∘ tableEquiv T from rfl,
    ← PMF.bind_map, Cslib.Probability.PMF.uniformOfFintype_map_equiv,
    ← Cslib.Probability.PMF.uniformOfFintype_prod]
  simp only [hitLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def]

end Main

/-- **The CTR_DRBG next output in the ideal-cipher model, with leaky key states.** For an
adversary making at most `q` forward or inverse cipher queries, and an observation of the run
that is `(ε j, δ j)`-pairwise close as a function of the key `K_j` of state `j` whenever every
other value of the run is fixed, the next output is close to a uniform block within
`∑ j, (q · exp (ε j)/|Block|² + δ j) + C(T+1, 2)/|Block|² + 6T/|Block|`. For AES-256
(`|Block| = 2¹²⁸`) this is `∑_{j=0}^{T} (q·e^{ε_j}/2²⁵⁶ + δ_j) + C(T+1, 2)/2²⁵⁶ + 6T/2¹²⁸`. -/
theorem closeTo_nextOutput (c : Counter Block) {T : ℕ} [MeasurableSpace O]
    [DiscreteMeasurableSpace O] (L : Run T Block → PMF O)
    (A : View T Block O → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)
    {q : ℕ} (hA : ∀ v ch, (A v ch).IsQueryBounded q) {ε : Fin (T + 1) → ℝ}
    {δ : Fin (T + 1) → ℝ≥0∞}
    (hL : ∀ j (r : Run T Block),
      Privacy.PairwiseClose (fun K => (L (r.setKey j K)).toMeasure) (ε j) (δ j)) :
    CloseTo (nextOutput c T L A true) (nextOutput c T L A false)
      (∑ j, (q * ENNReal.ofReal (Real.exp (ε j)) / (Fintype.card Block : ℝ≥0∞) ^ 2 + δ j) +
        (T + 1).choose 2 / (Fintype.card Block : ℝ≥0∞) ^ 2 + 6 * T / Fintype.card Block) :=
  (closeTo_nextOutput_splitWorld c L A).mono (toOuterMeasure_splitWorld_bad_le c L A hA hL)

end Cslib.CtrDrbg
