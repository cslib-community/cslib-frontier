/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FROST.Scheme
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Static-corruption FROST security notion, Shamir equivocation, and signing simulation

This module defines the **single-round, non-concurrent, trusted-dealer** static-corruption EUF-CMA
security notion for word-level FROST (`FROSTSingleRoundSecure`, an intermediate security step after
Komlo and Goldberg, SAC 2020), and proves the first two hops of the reduction to
`PrimeOrderGroupFamily.DiscreteLog`:

1. **Shamir polynomial equivocation** (`equivocated_frostKeyGen`,
   `equivocated_vks_and_corruptShares`): padding a static corruption set `corrupt` (`< threshold`)
   to size `threshold - 1` (`padCorruptIndices`) decouples the group secret key `sk` from the
   `threshold - 1` padded shares, while interpolating all `parties` verification shares from `pk`
   and those shares via `frostInterpVK`.
2. **Signing-oracle simulation and aggregate-commitment collision bound**
   (`closeTo_frostGameHandler_simUnif`): replacing `sampleExp` with exact uniform draws on
   `ZMod q` costs `2 * B * parties / 2 ^ n`, and replacing real partial signatures with
   `frostSimCommitPair` / `frostSimReplies` agrees identically outside an aggregate commitment
   collision `sigPt ∈ roCache`, bounded by `2 * B ^ 2 * (parties + 1) / q`.

In this model, each `frostSignSession` call is atomic: the adversary supplies
`(quorum, msg, corruptCommits)` before observing honest round-1 commitments, and key generation
uses a trusted dealer (`frostKeyGen`). Full interactive two-round / concurrent FROST security and
Pedersen DKG setup remain open (tracked under `#5293`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.frostCorruptValid`: validates static corruption sets.
* `Cslib.Crypto.PrimeOrderGroupFamily.FROSTForger`,
  `Cslib.Crypto.PrimeOrderGroupFamily.FROSTForger.IsPPT`: two-stage static-corruption ROM forger.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostGameHandler`,
  `Cslib.Crypto.PrimeOrderGroupFamily.frostEufCmaGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.FROSTSingleRoundSecure`: single-round, non-concurrent,
  trusted-dealer static-corruption EUF-CMA game and notion.
* `Cslib.Crypto.PrimeOrderGroupFamily.padCorruptIndices`, `polyOfFin`, `frostKeyTupleOfPoly`,
  `evalAtNodesEquiv`, `equivocatedVec`: Shamir polynomial equivocation helpers.
* `Cslib.Crypto.PrimeOrderGroupFamily.sampleNoncesUnif`, `frostSimCommitsB`, `frostSimReplies`,
  `frostSimUnifTail`, `frostSimUnifSignStep`, `frostSimUnifHandler`: simulated signing oracle.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.equivocated_frostKeyGen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equivocated_vks_and_corruptShares`: Shamir key-generation
  equivocation.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_frostGameHandler_simUnif`: statistical closeness
  from real signing to the simulated signing oracle.

## References

* C. Komlo, I. Goldberg, *FROST: Flexible Round-Optimized Schnorr Threshold Signatures*, SAC 2020.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.FROST
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)


/-- Validate a statically corrupted party list: duplicate-free, all entries `< parties`, and
strictly fewer than `threshold` corrupted parties. -/
@[expose] def frostCorruptValid (parties threshold : ℕ) (corrupt : List ℕ) : Bool :=
  corrupt.all (fun i => decide (corrupt.count i = 1) && decide (i < parties)) &&
    decide (corrupt.length < threshold)

theorem frostCorruptValid_iff (parties threshold : ℕ) (corrupt : List ℕ) :
    frostCorruptValid parties threshold corrupt = true ↔
      corrupt.Nodup ∧ (∀ i ∈ corrupt, i < parties) ∧ corrupt.length < threshold := by
  simp only [frostCorruptValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.nodup_iff_count_eq_one]
  constructor
  · rintro ⟨h, hlen⟩
    exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2, hlen⟩
  · rintro ⟨hn, hl, hlen⟩
    exact ⟨fun i hi => ⟨hn i hi, hl i hi⟩, hlen⟩

/-- Two-stage static-corruption FROST forger: `chooseCorrupt` picks the corrupted subset and
passes auxiliary state to `forge`, which queries channel `false` (`frostSignSession`) and
channel `true` (shared lazy ROM). -/
structure FROSTForger where
  /-- Stage 1: given `(1^n, d)`, select `corrupt` and initial state `st1`. -/
  chooseCorrupt : ℕ → F.Desc → ProbComp (List ℕ × List Bool)
  /-- Stage 2: given `(1^n, encFROSTForgeInput ...)`, forge `(msg, sig)`. -/
  forge : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)

/-- Both stages of a `FROSTForger` are uniform strict PPT / strict oracle PPT. -/
@[expose] def FROSTForger.IsPPT {F : PrimeOrderGroupFamily} (A : FROSTForger F) : Prop :=
  IsPPTOn (encProd encUnary F.encDesc) (encProd (encList encNat) encBits)
    (fun p => A.chooseCorrupt p.1 p.2) ∧
  IsOraclePPT (encProd encBits encBits) A.forge

/-- Combined stateful oracle handler for the FROST EUF-CMA experiment: channel `false` invokes
`frostSignSession` and records `msg` in `signedMsgs` on valid sessions; channel `true` answers
`width`-bit random-oracle queries lazily via `frostLazyROM`. -/
@[expose] noncomputable def frostGameHandler (isElem : F.Desc × List Bool → Bool) (n : ℕ)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (corrupt shares : List ℕ) :
    Bool × List Bool →
      StateT (List (List Bool × BitString width) × List (List Bool)) PMF (List Bool)
  | (false, reqWord), (ro, msgs) =>
    let req := decFROSTSignReq.decode reqWord
    let valid := frostQuorumValid parties threshold req.quorum &&
      F.frostCorruptCommitsValid isElem d corrupt req.quorum req.corruptCommits
    let msgs' := if valid then req.msg :: msgs else msgs
    (ProbOracleComp.runWith (frostLazyROM width)
      (F.frostSignSession isElem n d parties threshold width pk corrupt shares reqWord) ro).map
      fun (ans, ro') => (ans, (ro', msgs'))
  | (true, w), (ro, msgs) =>
    (frostLazyROM width ((), w) ro).map fun (ans, ro') => (ans, (ro', msgs))

/-- Static-corruption, single-round, non-concurrent, trusted-dealer EUF-CMA game for word-level
FROST. The adversary commits to `corruptCommits` before observing honest round-1 commitments in each
`frostSignSession` call; interactive two-round / concurrent sessions and Pedersen DKG remain open
(tracked under `#5293`). -/
@[expose] noncomputable def frostEufCmaGame (isElem : F.Desc × List Bool → Bool)
    (description : ℕ → F.Desc) (parties threshold width : ℕ → ℕ)
    (A : FROSTForger F) (n : ℕ) : Game := do
  let d := description n
  let (corrupt, st1) ← ProbComp.eval (A.chooseCorrupt n d)
  if frostCorruptValid (parties n) (threshold n) corrupt then
    let (pk, vks, shares) ← ProbComp.eval (F.frostKeyGen n d (parties n) (threshold n))
    let corruptShares := corrupt.map fun i => (i, shares.getD i 0)
    let forgeIn := encFROSTForgeInput ⟨pk, vks, corruptShares, st1⟩
    let ((msg, sig), (ro, signedMsgs)) ← ProbOracleComp.runWith
      (F.frostGameHandler isElem n d (parties n) (threshold n) (width n) pk corrupt shares)
      (A.forge n forgeIn) ([], [])
    if msg ∈ signedMsgs then
      return false
    else
      let (verified, _) ← ProbOracleComp.runWith (frostLazyROM (width n))
        (F.frostVerifyWord d (width n) pk msg sig) ro
      return verified
  else
    return false

/-- Static-corruption, single-round, non-concurrent, trusted-dealer EUF-CMA security for
word-level FROST (an intermediate step after Komlo and Goldberg, SAC 2020; interactive two-round /
concurrent sessions and Pedersen DKG remain open under `#5293`): every efficient two-stage forger
succeeds in `frostEufCmaGame` with negligible probability. -/
@[expose] def FROSTSingleRoundSecure (isElem : F.Desc × List Bool → Bool)
    (description : ℕ → F.Desc) (parties threshold width : ℕ → ℕ) : Prop :=
  ∀ A : FROSTForger F, A.IsPPT →
    Negligible fun n => Game.succProbability (F.frostEufCmaGame isElem description parties
      threshold width A n)

theorem frostEufCmaGame_eq_pure_false_of_threshold_zero (isElem : F.Desc × List Bool → Bool)
    (description : ℕ → F.Desc) (parties threshold width : ℕ → ℕ) (A : FROSTForger F) (n : ℕ)
    (ht0 : threshold n = 0) :
    F.frostEufCmaGame isElem description parties threshold width A n = PMF.pure false := by
  unfold frostEufCmaGame
  have hfalse : ∀ corrupt, frostCorruptValid (parties n) (threshold n) corrupt = false := fun c =>
    by simp [frostCorruptValid, ht0]
  simp [hfalse]

/-! ### 2. Padding static corruptions and Shamir polynomial equivocation -/

/-- Pad statically corrupted party indices to length `threshold - 1` using the lowest uncorrupted
party indices `< parties`. -/
@[expose] def padCorruptIndices (parties threshold : ℕ) (corrupt : List ℕ) : List ℕ :=
  corrupt ++ ((List.range parties).filter fun i => !corrupt.contains i).take
    (threshold - 1 - corrupt.length)

private theorem padCorruptIndices_nodup {parties threshold : ℕ} {corrupt : List ℕ}
    (hc : corrupt.Nodup) : (padCorruptIndices parties threshold corrupt).Nodup := by
  refine hc.append (List.Sublist.nodup (List.take_sublist _ _) (List.nodup_range.filter _)) ?_
  intro x hx hmem
  have hfilt := List.mem_of_mem_take hmem
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true'] at hfilt
  rw [List.contains_iff_mem.mpr hx] at hfilt
  simp at hfilt

private theorem padCorruptIndices_lt {parties threshold : ℕ} {corrupt : List ℕ}
    (hlt : ∀ c ∈ corrupt, c < parties) :
    ∀ i ∈ padCorruptIndices parties threshold corrupt, i < parties := by
  intro i hi
  simp only [padCorruptIndices, List.mem_append] at hi
  rcases hi with hi | hi
  · exact hlt i hi
  · have hfilt := List.mem_of_mem_take hi
    simp only [List.mem_filter, List.mem_range] at hfilt
    exact hfilt.1

private theorem padCorruptIndices_length {parties threshold : ℕ} (ht : 1 ≤ threshold)
    (hp : threshold ≤ parties) {corrupt : List ℕ}
    (hv : frostCorruptValid parties threshold corrupt = true) :
    (padCorruptIndices parties threshold corrupt).length = threshold - 1 := by
  obtain ⟨hc, _, hlen⟩ := (frostCorruptValid_iff parties threshold corrupt).mp hv
  let hit := (List.range parties).filter fun i => corrupt.contains i
  let miss := (List.range parties).filter fun i => !corrupt.contains i
  have hsplit : ∀ l : List ℕ, (l.filter (fun i => corrupt.contains i)).length +
      (l.filter (fun i => !corrupt.contains i)).length = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.filter_cons, List.filter_cons]
      cases corrupt.contains a
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]
        omega
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_cons]
        omega
  have hsum : hit.length + miss.length = parties := by
    simpa [hit, miss] using hsplit (List.range parties)
  have hhitLe : hit.length ≤ corrupt.length := by
    have hnod : hit.Nodup := List.nodup_range.filter _
    have hsub : hit ⊆ corrupt := fun x hx => by
      simp only [hit, List.mem_filter, List.contains_iff_mem] at hx
      exact hx.2
    simpa [List.toFinset_card_of_nodup hnod, List.toFinset_card_of_nodup hc] using
      Finset.card_le_card (Finset.subset_iff.mpr fun x hx =>
        List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
  have htake : threshold - 1 - corrupt.length ≤ miss.length := by omega
  change (corrupt ++ miss.take (threshold - 1 - corrupt.length)).length = threshold - 1
  simp only [List.length_append, List.length_take]
  omega

theorem computableInPolyTime_padCorruptIndices {α : Type} {enc : α ↪ List Bool}
    {parties threshold : α → ℕ} {corrupt : α → List ℕ}
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat)) :
    ComputableInPolyTime (fun a => padCorruptIndices (parties a) (threshold a) (corrupt a))
      enc (encList encNat) := by
  unfold padCorruptIndices
  have hrange : ComputableInPolyTime (fun a => List.range (parties a)) enc (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hp
  have hmem : ComputableInPolyTime (fun p : α × ℕ => !(corrupt p.1).contains p.2)
      (encProd enc encNat) encBool := by
    polytime
  have hfilt := ComputableInPolyTime.filterWithInput (test := fun a i => !(corrupt a).contains i)
    hrange hmem
  have hcnt : ComputableInPolyTime (fun a => threshold a - 1 - (corrupt a).length)
      enc encUnary := by
    polytime
  have htake : ComputableInPolyTime
      (fun a => ((List.range (parties a)).filter fun i => !(corrupt a).contains i).take
        (threshold a - 1 - (corrupt a).length)) enc (encList encNat) := by
    polytime
  polytime

/-- Polynomial of degree `< k` with coefficient vector `c : Fin k → ZMod q`. -/
noncomputable def polyOfFin {q k : ℕ} (c : Fin k → ZMod q) : Polynomial (ZMod q) :=
  ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ i.val

private theorem degree_polyOfFin_lt {q k : ℕ} (c : Fin k → ZMod q) :
    (polyOfFin c).degree < k := by
  classical
  refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun i _ => ?_
  exact (Polynomial.degree_C_mul_X_pow_le i.val (c i)).trans_lt
    (WithBot.coe_lt_coe.mpr i.isLt)

private theorem polyOfCoeffs_eq_polyOfFin {q : ℕ} (coeffs : List ℕ) :
    polyOfCoeffs q coeffs = polyOfFin fun i : Fin coeffs.length => (coeffs[i] : ZMod q) := by
  induction coeffs with
  | nil => simp [polyOfCoeffs, polyOfFin]
  | cons a rest ih =>
    simp only [polyOfCoeffs_cons, ih, polyOfFin, Finset.sum_mul, mul_assoc, ← pow_succ,
      List.length_cons]
    symm
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    congr 1

private theorem polyOfFin_sub {q k : ℕ} (c₁ c₂ : Fin k → ZMod q) :
    polyOfFin c₁ - polyOfFin c₂ = polyOfFin fun i => c₁ i - c₂ i := by
  simp only [polyOfFin, ← Finset.sum_sub_distrib, ← sub_mul, ← map_sub]

private theorem coeff_polyOfFin {q k : ℕ} (c : Fin k → ZMod q) (j : Fin k) :
    (polyOfFin c).coeff j.val = c j := by
  classical
  simp only [polyOfFin, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    simp [hne]
  · simp

private noncomputable def evalAtNodes {q k : ℕ} (nodes : List ℕ)
    (c : Fin k → ZMod q) : Fin k → ZMod q :=
  fun i => (polyOfFin c).eval (nodes.getD i.val 0 : ZMod q)

private theorem bijective_evalAtNodes {q k : ℕ} [Fact q.Prime] {nodes : List ℕ}
    (hlen : nodes.length = k) (hnodup : (nodes.map (Nat.cast : ℕ → ZMod q)).Nodup) :
    Function.Bijective (evalAtNodes (q := q) (k := k) nodes) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun c₁ c₂ heq => ?_, rfl⟩
  let P : Polynomial (ZMod q) := polyOfFin fun i => c₁ i - c₂ i
  have hP0 : P = 0 := by
    by_contra hne
    have hinj : Function.Injective fun i : Fin k => (nodes.getD i.val 0 : ZMod q) := by
      intro i j hij
      have hnode : ∀ l : Fin k, (nodes.map (Nat.cast : ℕ → ZMod q))[l.val]'(by
          rw [List.length_map, hlen]; exact l.isLt) = (nodes.getD l.val 0 : ZMod q) := fun l => by
        have hlt : l.val < nodes.length := by rw [hlen]; exact l.isLt
        rw [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
          Option.getD_some]
      have hi : i.val < (nodes.map (Nat.cast : ℕ → ZMod q)).length := by
        rw [List.length_map, hlen]; exact i.isLt
      have hj : j.val < (nodes.map (Nat.cast : ℕ → ZMod q)).length := by
        rw [List.length_map, hlen]; exact j.isLt
      have hcast : (nodes.map (Nat.cast : ℕ → ZMod q))[i.val]'hi =
          (nodes.map (Nat.cast : ℕ → ZMod q))[j.val]'hj :=
        (hnode i).trans (hij.trans (hnode j).symm)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hcast)
    let S : Finset (ZMod q) := Finset.univ.image fun i : Fin k => (nodes.getD i.val 0 : ZMod q)
    have hcard : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hsub : S ⊆ P.roots.toFinset := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      have hi := congrFun heq i
      simp only [P, ← polyOfFin_sub, Polynomial.eval_sub, evalAtNodes] at hi ⊢
      exact sub_eq_zero.mpr hi
    have hle : k ≤ P.natDegree :=
      hcard ▸ (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
    have hdeg := degree_polyOfFin_lt (fun i => c₁ i - c₂ i)
    rw [Polynomial.degree_eq_natDegree hne] at hdeg
    have hnat : P.natDegree < k := WithBot.coe_lt_coe.mp hdeg
    omega
  funext j
  have hc := congrArg (fun p : Polynomial (ZMod q) => p.coeff j.val) hP0
  rw [coeff_polyOfFin, Polynomial.coeff_zero] at hc
  exact sub_eq_zero.mp hc

private theorem eval_polyMod_lt {q : ℕ} (hq : 0 < q) (coeffs : List ℕ) (hne : coeffs ≠ [])
    (x : ℕ) : evalPolyMod q coeffs x < q := by
  unfold evalPolyMod
  have hrev : coeffs.reverse ≠ [] := by simpa using hne
  obtain ⟨r, rs, hrs⟩ := List.exists_cons_of_ne_nil hrev
  suffices h : ∀ (l : List ℕ) (acc : ℕ), l ≠ [] → l.foldl (fun a b => (b + a * x) % q) acc < q from
    h coeffs.reverse 0 hrev
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _ hnil; exact absurd rfl hnil
  | append_singleton l' a _ =>
    intro acc _
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact Nat.mod_lt _ hq

private theorem eval_polyMod_eq_val {q : ℕ} (hq : 0 < q) {coeffs : List ℕ} (hne : coeffs ≠ [])
    (x : ℕ) : evalPolyMod q coeffs x = ((polyOfCoeffs q coeffs).eval (x : ZMod q)).val := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [← evalPolyMod_cast, ZMod.val_natCast_of_lt (eval_polyMod_lt hq coeffs hne x)]

/-- Group public key, verification shares, and secret shares determined by polynomial `f`. -/
noncomputable def frostKeyTupleOfPoly (d : F.Desc) (parties : ℕ)
    (f : Polynomial (ZMod (F.order d))) : List Bool × List (List Bool) × List ℕ :=
  let pk := F.encode d (f.eval 0 • F.generator d)
  let shares := (List.range parties).map fun i : ℕ => (f.eval ((i : ZMod (F.order d)) + 1)).val
  let vks := shares.map fun (s : ℕ) => F.encode d ((s : ZMod (F.order d)) • F.generator d)
  (pk, vks, shares)

theorem frostKeyTupleOfPoly_vks_getD
    (d : F.Desc) (parties : ℕ) (f : Polynomial (ZMod (F.order d))) :
    let (_, vks, shares) := F.frostKeyTupleOfPoly d parties f
    ∀ i < parties,
      vks.getD i [] = F.encode d ((shares.getD i 0 : ZMod (F.order d)) • F.generator d) := by
  intro i hi
  let tup := F.frostKeyTupleOfPoly d parties f
  change tup.2.1.getD i [] = F.encode d ((tup.2.2.getD i 0 : ZMod (F.order d)) • F.generator d)
  have hsh : tup.2.2.length = parties := by simp [tup, frostKeyTupleOfPoly]
  have hvk : tup.2.1 =
      tup.2.2.map (fun s : ℕ => F.encode d ((s : ZMod (F.order d)) • F.generator d)) := rfl
  rw [hvk, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : tup.2.2[i]? with
  | none =>
    exfalso
    have := List.getElem?_eq_none_iff.mp h
    omega
  | some _ => rfl

private theorem polyOfCoeffs_ofFn {q threshold : ℕ} (v : Fin threshold → ℕ) :
    polyOfCoeffs q (List.ofFn v) = polyOfFin fun i : Fin threshold => (v i : ZMod q) := by
  rw [polyOfCoeffs_eq_polyOfFin, polyOfFin, polyOfFin]
  refine Fintype.sum_equiv (finCongr (List.length_ofFn (f := v))) _ _ fun i => ?_
  change Polynomial.C ((List.ofFn v)[i.val] : ZMod q) * Polynomial.X ^ i.val = _
  rw [List.getElem_ofFn]
  rfl

private theorem headD_ofFn {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α) (d : α) :
    (List.ofFn f).headD d = f ⟨0, hn⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [List.ofFn_succ]

theorem closeTo_frostKeyGen_uniform (n : ℕ) (d : F.Desc) (parties threshold : ℕ)
    (ht : 1 ≤ threshold) :
    CloseTo (ProbComp.eval (F.frostKeyGen n d parties threshold))
      ((PMF.uniformOfFintype (Fin threshold → ZMod (F.order d))).map fun c =>
        F.frostKeyTupleOfPoly d parties (polyOfFin c)) (threshold / 2 ^ n : ℝ≥0) := by
  refine Game.closeTo_iff_forall_advantage_bind_le.mpr fun test => ?_
  simp only [frostKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_iid,
    pmf_norm]
  have hne : ∀ v : Fin threshold → ℕ, List.ofFn v ≠ [] := fun v h0 => by
    have := congrArg List.length h0; simp at this; omega
  have hfn : ((PMF.iid (ProbComp.eval (F.sampleExp n d)) threshold).bind fun v =>
      test (
        F.smul (d, (List.ofFn v).headD 0 % F.order d, F.encode d (F.generator d)),
        ((List.range parties).map fun i => evalPolyMod (F.order d) (List.ofFn v) (i + 1)).map
          (fun s => F.smul (d, s, F.encode d (F.generator d))),
        (List.range parties).map fun i => evalPolyMod (F.order d) (List.ofFn v) (i + 1))) =
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) threshold).bind fun v =>
        test (F.frostKeyTupleOfPoly d parties
          (polyOfFin fun i => (v i : ZMod (F.order d))))) := by
    refine congrArg _ (funext fun v => congrArg test ?_)
    have hsk : (List.ofFn v).headD 0 % F.order d =
        ((polyOfFin fun i : Fin threshold => (v i : ZMod (F.order d))).eval 0).val := by
      rw [← polyOfCoeffs_ofFn, evalPolyMod_zero_coeff _ (hne v),
        headD_ofFn (Nat.succ_le_iff.mp ht) v 0, ZMod.val_natCast]
    have hsh : ((List.range parties).map fun i => evalPolyMod (F.order d) (List.ofFn v) (i + 1)) =
        (List.range parties).map fun i : ℕ =>
          ((polyOfFin fun j : Fin threshold => (v j : ZMod (F.order d))).eval
            ((i : ZMod (F.order d)) + 1)).val := by
      refine List.map_congr_left fun i _ => ?_
      rw [eval_polyMod_eq_val (F.prime_order d).pos (hne v), polyOfCoeffs_ofFn, Nat.cast_add,
        Nat.cast_one]
    dsimp only [frostKeyTupleOfPoly]
    rw [F.smul_encode, hsk, ZMod.natCast_zmod_val, hsh]
    simp only [F.smul_encode]
  rw [hfn]
  have hadv := F.advantage_bind_iid_sampleExp_le n d threshold
    (fun c => test (F.frostKeyTupleOfPoly d parties (polyOfFin c)))
  simpa only [Probability.PMF.iid_uniformOfFintype, PMF.bind_map, Function.comp_def] using hadv

theorem uniformOfFintype_fin_succ (α : Type*) [Fintype α] [Nonempty α] (m : ℕ) :
    PMF.uniformOfFintype (Fin (m + 1) → α) =
      (PMF.uniformOfFintype α).bind fun x =>
        (PMF.uniformOfFintype (Fin m → α)).map fun xs => Fin.cons x xs := by
  classical
  ext v
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]
  have hterm : ∀ x : α, ∑' xs : Fin m → α,
      (if v = Fin.cons x xs then ((Fintype.card α : ℝ≥0∞) ^ m)⁻¹ else 0) =
      if x = v 0 then ((Fintype.card α : ℝ≥0∞) ^ m)⁻¹ else 0 := by
    intro x
    by_cases hx : x = v 0
    · subst hx
      rw [tsum_eq_single (fun i : Fin m => v i.succ)]
      · have htail : v = Fin.cons (v 0) (fun i : Fin m => v i.succ) := (Fin.cons_self_tail v).symm
        simp only [← htail, ↓reduceIte]
      · intro xs hxs
        have hne : v ≠ Fin.cons (v 0) xs := fun heq => hxs (funext fun i => by
          simpa using congrFun heq.symm i.succ)
        simp only [hne, ↓reduceIte]
    · simp only [hx, ↓reduceIte, tsum_fintype]
      refine Finset.sum_eq_zero fun xs _ => ?_
      have hne : v ≠ Fin.cons x xs := fun heq => hx (by simpa using congrFun heq.symm 0)
      simp only [hne, ↓reduceIte]
  simp_rw [hterm]
  rw [tsum_eq_single (v 0) (fun x hx => by simp only [hx, ↓reduceIte, mul_zero])]
  have hinj : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [↓reduceIte, pow_succ', ENNReal.mul_inv (Or.inl hinj) (Or.inl (by simp))]

/-- Bijection between degree-`< threshold` coefficient vectors and evaluations at `0` plus the
padded corruption nodes. -/
noncomputable def evalAtNodesEquiv (d : F.Desc) {parties threshold : ℕ}
    (ht : 1 ≤ threshold) (htp : threshold ≤ parties) (hpq : parties < F.order d)
    {corrupt : List ℕ} (hv : frostCorruptValid parties threshold corrupt = true) :
    (Fin threshold → ZMod (F.order d)) ≃ (Fin threshold → ZMod (F.order d)) :=
  Equiv.ofBijective
    (evalAtNodes (0 :: (padCorruptIndices parties threshold corrupt).map (· + 1))) (by
    have hc := (frostCorruptValid_iff parties threshold corrupt).mp hv
    have hnod : ((0 :: (padCorruptIndices parties threshold corrupt).map (· + 1)).map
        (Nat.cast : ℕ → ZMod (F.order d))).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, shamirNodes_nodup_zmod hpq (padCorruptIndices_nodup hc.1)
        (padCorruptIndices_lt hc.2.1)⟩
      simp only [List.mem_map, not_exists, not_and]
      intro x ⟨j, hj, hjeq⟩ heq
      subst hjeq
      have hj1 : j + 1 < F.order d :=
        (Nat.succ_le_of_lt (padCorruptIndices_lt hc.2.1 j hj)).trans_lt hpq
      have hj0 := (ZMod.natCast_eq_natCast_iff' 0 (j + 1) (F.order d)).mp heq.symm
      rw [Nat.mod_eq_of_lt hj1, Nat.zero_mod] at hj0
      omega
    exact bijective_evalAtNodes
      (by simp [padCorruptIndices_length ht htp hv]; omega) hnod)

/-- Evaluation vector placing `x` at `0` and `xs` at the padded corruption nodes. -/
def equivocatedVec {α : Type*} {t : ℕ} (ht : 1 ≤ t)
    (x : α) (xs : Fin (t - 1) → α) : Fin t → α :=
  (Fin.cons x xs) ∘ (finCongr (Nat.sub_add_cancel ht)).symm

theorem equivocated_frostKeyGen (d : F.Desc) {parties threshold : ℕ}
    (ht : 1 ≤ threshold) (htp : threshold ≤ parties) (hpq : parties < F.order d)
    {corrupt : List ℕ} (hv : frostCorruptValid parties threshold corrupt = true)
    (k : List Bool × List (List Bool) × List ℕ → Game) :
    ((PMF.uniformOfFintype (Fin threshold → ZMod (F.order d))).bind fun c =>
        k (F.frostKeyTupleOfPoly d parties (polyOfFin c))) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk =>
        (PMF.uniformOfFintype (Fin (threshold - 1) → ZMod (F.order d))).bind fun augShares =>
          let e := F.evalAtNodesEquiv d ht htp hpq hv
          let c := e.symm (equivocatedVec ht sk augShares)
          k (F.frostKeyTupleOfPoly d parties (polyOfFin c))) := by
  classical
  let e := F.evalAtNodesEquiv d ht htp hpq hv
  have he : (PMF.uniformOfFintype (Fin threshold → ZMod (F.order d))).map e.symm =
      PMF.uniformOfFintype (Fin threshold → ZMod (F.order d)) := by
    ext y
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply]
    rw [tsum_eq_single (e y) (fun x hx => by
      have : y ≠ e.symm x := fun h => hx (e.eq_symm_apply.mp h).symm
      simp [this])]
    simp
  conv_lhs =>
    rw [← he, PMF.bind_map]
  obtain ⟨m, rfl⟩ : ∃ m, threshold = m + 1 := ⟨threshold - 1, by omega⟩
  rw [uniformOfFintype_fin_succ (ZMod (F.order d)) m, PMF.bind_bind]
  refine congrArg _ (funext fun sk => ?_)
  rw [PMF.bind_map]
  refine congrArg _ (funext fun augShares => ?_)
  have hvec : Fin.cons sk augShares = equivocatedVec ht sk augShares := by
    ext i
    rfl
  simp only [Function.comp_def, hvec]
  rfl

private theorem equivocated_vks_eq (d : F.Desc) {parties threshold : ℕ}
    (ht : 1 ≤ threshold) (htp : threshold ≤ parties) (hpq : parties < F.order d)
    {corrupt : List ℕ} (hv : frostCorruptValid parties threshold corrupt = true)
    (sk : ZMod (F.order d)) (augShares : Fin (threshold - 1) → ZMod (F.order d))
    (hf0 : (polyOfFin ((F.evalAtNodesEquiv d ht htp hpq hv).symm
      (equivocatedVec ht sk augShares))).eval 0 = sk)
    (hfk : ∀ k (hk : k < (padCorruptIndices parties threshold corrupt).length),
      (((List.ofFn fun j => (augShares j).val)[k]'(by
          rw [List.length_ofFn, ← padCorruptIndices_length ht htp hv]; exact hk) : ℕ) :
        ZMod (F.order d)) =
        (polyOfFin ((F.evalAtNodesEquiv d ht htp hpq hv).symm
          (equivocatedVec ht sk augShares))).eval
          ((padCorruptIndices parties threshold corrupt)[k] + 1 : ZMod (F.order d))) :
    let augSet := padCorruptIndices parties threshold corrupt
    let f := polyOfFin ((F.evalAtNodesEquiv d ht htp hpq hv).symm
      (equivocatedVec ht sk augShares))
    (F.frostKeyTupleOfPoly d parties f).2.1 =
      (List.range parties).map (fun i =>
        F.frostInterpVK d (F.encode d (sk • F.generator d)) augSet
          (List.ofFn fun k => (augShares k).val) i) := by
  have hc := (frostCorruptValid_iff parties threshold corrupt).mp hv
  let augSet := padCorruptIndices parties threshold corrupt
  have hal : augSet.length = threshold - 1 := padCorruptIndices_length ht htp hv
  let y : Fin threshold → ZMod (F.order d) := equivocatedVec ht sk augShares
  let f := polyOfFin ((F.evalAtNodesEquiv d ht htp hpq hv).symm y)
  simp only [frostKeyTupleOfPoly, List.map_map, Function.comp_def, ZMod.natCast_zmod_val]
  refine List.map_congr_left fun i _ => ?_
  have hdeg : f.degree < 1 + augSet.length := by
    have h1 : (threshold : WithBot ℕ) = 1 + augSet.length := by norm_cast; omega
    exact h1 ▸ degree_polyOfFin_lt ((F.evalAtNodesEquiv d ht htp hpq hv).symm y)
  have hsharesLen : (List.ofFn fun j => (augShares j).val).length = augSet.length := by
    rw [List.length_ofFn, hal]
  have hfk' : F.frostInterpVK d (F.encode d (f.eval 0 • F.generator d)) augSet
      (List.ofFn fun j => (augShares j).val) i =
      F.encode d (f.eval (i + 1 : ZMod (F.order d)) • F.generator d) :=
    F.frostInterpVK_eval d hpq (padCorruptIndices_nodup hc.1) (padCorruptIndices_lt hc.2.1) f
      hdeg (List.ofFn fun j => (augShares j).val) hsharesLen hfk i
  have hsk0 : F.encode d (sk • F.generator d) = F.encode d (f.eval 0 • F.generator d) := by
    rw [hf0]
  dsimp only [y, f, augSet] at hfk' hsk0
  rw [hsk0]
  exact hfk'.symm

private theorem equivocated_corruptShares_eq (d : F.Desc) {parties threshold : ℕ}
    (ht : 1 ≤ threshold) (htp : threshold ≤ parties) (hpq : parties < F.order d)
    {corrupt : List ℕ} (hv : frostCorruptValid parties threshold corrupt = true)
    (sk : ZMod (F.order d)) (augShares : Fin (threshold - 1) → ZMod (F.order d))
    (hfk : ∀ k (hk : k < (padCorruptIndices parties threshold corrupt).length),
      (((List.ofFn fun j => (augShares j).val)[k]'(by
          rw [List.length_ofFn, ← padCorruptIndices_length ht htp hv]; exact hk) : ℕ) :
        ZMod (F.order d)) =
        (polyOfFin ((F.evalAtNodesEquiv d ht htp hpq hv).symm
          (equivocatedVec ht sk augShares))).eval
          ((padCorruptIndices parties threshold corrupt)[k] + 1 : ZMod (F.order d))) :
    let f := polyOfFin ((F.evalAtNodesEquiv d ht htp hpq hv).symm
      (equivocatedVec ht sk augShares))
    corrupt.map (fun i => (i, (F.frostKeyTupleOfPoly d parties f).2.2.getD i 0)) =
      corrupt.zip ((List.ofFn fun k => (augShares k).val).take corrupt.length) := by
  have hc := (frostCorruptValid_iff parties threshold corrupt).mp hv
  let augSet := padCorruptIndices parties threshold corrupt
  let f := polyOfFin ((F.evalAtNodesEquiv d ht htp hpq hv).symm
    (equivocatedVec ht sk augShares))
  have hlen_zip : corrupt.length =
      (corrupt.zip ((List.ofFn fun j => (augShares j).val).take corrupt.length)).length := by
    simp only [List.length_zip, List.length_take, List.length_ofFn]
    have := hc.2.2; omega
  refine List.ext_getElem (by simpa using hlen_zip) fun k hk₁ hk₂ => ?_
  simp only [List.length_map] at hk₁
  have hklt : k < augSet.length := hk₁.trans_le (by simp [augSet, padCorruptIndices])
  have hci : corrupt[k] < parties := hc.2.1 _ (List.getElem_mem hk₁)
  have haug : augSet[k] = corrupt[k] := by
    simp [augSet, padCorruptIndices, List.getElem_append_left hk₁]
  have hshk : ((F.frostKeyTupleOfPoly d parties f).2.2.getD corrupt[k] 0) =
      (augShares ⟨k, by omega⟩).val := by
    dsimp only [frostKeyTupleOfPoly]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hci,
      Option.map_some, Option.getD_some]
    have hfk' := hfk k hklt
    rw [haug] at hfk'
    simp only [List.getElem_ofFn, ZMod.natCast_zmod_val] at hfk'
    rw [hfk']
  rw [List.getElem_map, List.getElem_zip, hshk, List.getElem_take, List.getElem_ofFn]

theorem equivocated_vks_and_corruptShares (d : F.Desc) {parties threshold : ℕ}
    (ht : 1 ≤ threshold) (htp : threshold ≤ parties) (hpq : parties < F.order d)
    {corrupt : List ℕ} (hv : frostCorruptValid parties threshold corrupt = true)
    (sk : ZMod (F.order d)) (augShares : Fin (threshold - 1) → ZMod (F.order d)) :
    let augSet := padCorruptIndices parties threshold corrupt
    let e := F.evalAtNodesEquiv d ht htp hpq hv
    let f := polyOfFin (e.symm (equivocatedVec ht sk augShares))
    let (pk, vks, shares) := F.frostKeyTupleOfPoly d parties f
    pk = F.encode d (sk • F.generator d) ∧
    vks = (List.range parties).map (fun i =>
      F.frostInterpVK d (F.encode d (sk • F.generator d)) augSet
        (List.ofFn fun k => (augShares k).val) i) ∧
    corrupt.map (fun i => (i, shares.getD i 0)) =
      corrupt.zip ((List.ofFn fun k => (augShares k).val).take corrupt.length) ∧
    ∀ i < parties, ((shares.getD i 0 : ZMod (F.order d)) • F.generator d) =
      f.eval (i + 1 : ZMod (F.order d)) • F.generator d := by
  classical
  let augSet := padCorruptIndices parties threshold corrupt
  let nodes := 0 :: augSet.map (· + 1)
  let e := F.evalAtNodesEquiv d ht htp hpq hv
  let y : Fin threshold → ZMod (F.order d) := equivocatedVec ht sk augShares
  let f := polyOfFin (e.symm y)
  have heval : evalAtNodes nodes (e.symm y) = y := e.apply_symm_apply y
  have hf0 : f.eval 0 = sk := by
    simpa [evalAtNodes, nodes, f, y, equivocatedVec, Fin.cast] using congrFun heval ⟨0, ht⟩
  have hfk : ∀ k (hk : k < augSet.length),
      (((List.ofFn fun j => (augShares j).val)[k]'(by
          rw [List.length_ofFn, ← padCorruptIndices_length ht htp hv]; exact hk) : ℕ) :
        ZMod (F.order d)) = f.eval (augSet[k] + 1 : ZMod (F.order d)) := by
    intro k hk
    have hal : augSet.length = threshold - 1 := padCorruptIndices_length ht htp hv
    have hk' : k + 1 < threshold := by omega
    have hkv := congrFun heval ⟨k + 1, hk'⟩
    simp only [evalAtNodes, nodes, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some,
      Nat.cast_add, Nat.cast_one] at hkv
    rw [hkv]
    simp only [y, equivocatedVec, Function.comp_apply, List.getElem_ofFn, ZMod.natCast_zmod_val]
    have hsucc : (finCongr (Nat.sub_add_cancel ht)).symm ⟨k + 1, hk'⟩ =
        Fin.succ ⟨k, by omega⟩ := rfl
    rw [hsucc, Fin.cons_succ]
  have hpk : (F.frostKeyTupleOfPoly d parties f).1 = F.encode d (sk • F.generator d) := by
    change F.encode d (f.eval 0 • F.generator d) = F.encode d (sk • F.generator d)
    rw [hf0]
  refine ⟨hpk, F.equivocated_vks_eq d ht htp hpq hv sk augShares hf0 hfk,
    F.equivocated_corruptShares_eq d ht htp hpq hv sk augShares hfk, fun i hi => ?_⟩
  change (((F.frostKeyTupleOfPoly d parties f).2.2.getD i 0 : ZMod (F.order d)) • F.generator d) = _
  dsimp only [frostKeyTupleOfPoly]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, ZMod.natCast_zmod_val]

/-! ### 3. Simulator, `sampleExp` replacement, and aggregate-commitment collision bound -/

theorem closeTo_sampleExp_zmod (n : ℕ) (d : F.Desc) :
    CloseTo ((ProbComp.eval (F.sampleExp n d)).map fun k : ℕ => (k : ZMod (F.order d)))
      (PMF.uniformOfFintype (ZMod (F.order d))) (1 / 2 ^ n : ℝ≥0) :=
  (F.closeTo_uniform_sampleExp n d).symm

/-- Exact uniform sampling of honest signer `(d, e)` nonce pairs over `ZMod q`. -/
@[expose] noncomputable def sampleNoncesUnif (q : ℕ) [NeZero q] :
    List ℕ → PMF (List (ℕ × ℕ × ℕ))
  | [] => PMF.pure []
  | i :: rest =>
    (PMF.uniformOfFintype (ZMod q)).bind fun dZ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun eZ =>
        (sampleNoncesUnif q rest).map fun xs => (i, dZ.val, eZ.val) :: xs

private theorem closeTo_sampleNonces_unif (n : ℕ) (d : F.Desc) (l : List ℕ) :
    haveI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    CloseTo
      (ProbComp.eval (l.mapM fun i => do
        let dN ← F.sampleExp n d
        let eN ← F.sampleExp n d
        return (i, dN % F.order d, eN % F.order d)))
      (sampleNoncesUnif (F.order d) l)
      (((2 * l.length : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) : ℝ≥0) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  induction l with
  | nil => simp [sampleNoncesUnif]
  | cons i rest ih =>
    simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, bind_assoc, pure_bind,
      sampleNoncesUnif]
    have h1 : CloseTo ((ProbComp.eval (F.sampleExp n d)).map fun k : ℕ => (k : ZMod (F.order d)))
        (PMF.uniformOfFintype (ZMod (F.order d))) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
      closeTo_sampleExp_zmod F n d
    have hL : ((ProbComp.eval (F.sampleExp n d)).bind fun dN =>
        (ProbComp.eval (F.sampleExp n d)).bind fun eN =>
          (ProbComp.eval (rest.mapM fun j => do
            let dN' ← F.sampleExp n d
            let eN' ← F.sampleExp n d
            return (j, dN' % F.order d, eN' % F.order d))).bind fun xs =>
              PMF.pure ((i, dN % F.order d, eN % F.order d) :: xs)) =
        (((ProbComp.eval (F.sampleExp n d)).map fun k : ℕ => (k : ZMod (F.order d))).bind
          fun dZ =>
          ((ProbComp.eval (F.sampleExp n d)).map fun k : ℕ => (k : ZMod (F.order d))).bind
            fun eZ =>
            (ProbComp.eval (rest.mapM fun j => do
              let dN' ← F.sampleExp n d
              let eN' ← F.sampleExp n d
              return (j, dN' % F.order d, eN' % F.order d))).map fun xs =>
                (i, dZ.val, eZ.val) :: xs) := by
      simp only [PMF.bind_map, Function.comp_def, ZMod.val_natCast]
      rfl
    have hstep : CloseTo
        (((ProbComp.eval (F.sampleExp n d)).map fun k : ℕ => (k : ZMod (F.order d))).bind
          fun dZ =>
          ((ProbComp.eval (F.sampleExp n d)).map fun k : ℕ => (k : ZMod (F.order d))).bind
            fun eZ =>
            (ProbComp.eval (rest.mapM fun j => do
              let dN' ← F.sampleExp n d
              let eN' ← F.sampleExp n d
              return (j, dN' % F.order d, eN' % F.order d))).map fun xs =>
                (i, dZ.val, eZ.val) :: xs)
        (sampleNoncesUnif (F.order d) (i :: rest))
        (((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
          (((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + (((2 * rest.length : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0))) := by
      refine CloseTo.bind h1 fun dZ _ => CloseTo.bind h1 fun eZ _ => ?_
      exact ih.map fun xs => (i, dZ.val, eZ.val) :: xs
    have hsim : (((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
        (((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + (((2 * rest.length : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0))) =
        ((((2 * (i :: rest).length : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
      norm_cast
      simp only [List.length_cons, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      ring
    rw [hL]
    rwa [hsim] at hstep

private theorem sampleNoncesUnif_shift {q : ℕ} [NeZero q] (shift : ℕ → ZMod q) :
    ∀ {l : List ℕ} {β : Type*} (k : List (ℕ × ℕ × ℕ) → PMF β),
      (sampleNoncesUnif q l).bind (fun pairs =>
        k (pairs.map fun p => (p.1, ((p.2.1 : ZMod q) + shift p.1).val, p.2.2))) =
        (sampleNoncesUnif q l).bind k
  | [], _, k => by simp [sampleNoncesUnif]
  | i :: rest, β, k => by
    simp only [sampleNoncesUnif, pmf_norm, List.map_cons, ZMod.natCast_zmod_val]
    have hadd : (PMF.uniformOfFintype (ZMod q)).bind (fun dZ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun eZ =>
          (sampleNoncesUnif q rest).bind fun xs =>
            k ((i, (dZ + shift i).val, eZ.val) ::
              xs.map fun p => (p.1, ((p.2.1 : ZMod q) + shift p.1).val, p.2.2))) =
        (PMF.uniformOfFintype (ZMod q)).bind fun dZ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun eZ =>
            (sampleNoncesUnif q rest).bind fun xs =>
              k ((i, dZ.val, eZ.val) ::
                xs.map fun p => (p.1, ((p.2.1 : ZMod q) + shift p.1).val, p.2.2)) :=
      Probability.PMF.uniformOfFintype_bind_add_right (shift i) fun x =>
        (PMF.uniformOfFintype (ZMod q)).bind fun eZ =>
          (sampleNoncesUnif q rest).bind fun xs =>
            k ((i, x.val, eZ.val) ::
              xs.map fun p => (p.1, ((p.2.1 : ZMod q) + shift p.1).val, p.2.2))
    rw [hadd]
    refine congrArg _ (funext fun dZ => congrArg _ (funext fun eZ => ?_))
    exact sampleNoncesUnif_shift shift (fun xs => k ((i, dZ.val, eZ.val) :: xs))

private theorem sampleNoncesUnif_cons_comm {q : ℕ} [NeZero q] (h : ℕ) (rest : List ℕ)
    {β : Type*} (k : List (ℕ × ℕ × ℕ) → PMF β) :
    (sampleNoncesUnif q (h :: rest)).bind k =
      (sampleNoncesUnif q rest).bind fun restN =>
        (PMF.uniformOfFintype (ZMod q)).bind fun eZ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun dZ =>
            k ((h, dZ.val, eZ.val) :: restN) := by
  simp only [sampleNoncesUnif, pmf_norm]
  rw [PMF.bind_comm]
  have h1 : ((PMF.uniformOfFintype (ZMod q)).bind fun eZ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun dZ =>
        (sampleNoncesUnif q rest).bind fun restN =>
          k ((h, dZ.val, eZ.val) :: restN)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun eZ =>
        (sampleNoncesUnif q rest).bind fun restN =>
          (PMF.uniformOfFintype (ZMod q)).bind fun dZ =>
            k ((h, dZ.val, eZ.val) :: restN) :=
    congrArg _ (funext fun eZ => PMF.bind_comm _ _ _)
  rw [h1, PMF.bind_comm]

private theorem closeTo_probRunWith {Query State α : Type} {spec : Query → Type}
    (left right : (q : Query) → StateT State PMF (spec q))
    {program : ProbOracleComp spec α} {B : ℕ} (hB : program.IsQueryBounded B)
    {ε : ℝ≥0∞} (hstep : ∀ q s, CloseTo (left q s) (right q s) ε) (s : State) :
    CloseTo (ProbOracleComp.runWith left program s) (ProbOracleComp.runWith right program s)
      (B * ε) := by
  rw [ProbOracleComp.runWith, ProbOracleComp.runWith]
  refine Cslib.OracleComp.IsCostBounded.closeTo_runWith hB (fun q st => ?_) s
  cases q with
  | inl _ => simp [CloseTo.refl]
  | inr q => simpa using hstep q st

/-- Simulated round-1 commitment list `B` using `frostSimCommitPair` for honest signers. -/
@[expose] def frostSimCommitsB (d : F.Desc) (quorum corrupt : List ℕ)
    (vks : List (List Bool)) (corruptCommits : List (ℕ × FROSTCommitWord))
    (simNonces : List (ℕ × ℕ × ℕ)) (cNat : ℕ) : List (ℕ × FROSTCommitWord) :=
  quorum.map fun i =>
    if corrupt.contains i then (i, frostLookupCommit corruptCommits i)
    else (simNonces.lookup i).elim (i, ⟨[], []⟩) fun ue =>
      (i, F.frostSimCommitPair d (vks.getD i []) ue.1 ue.2
        (frostLagrangeWeight (F.order d) quorum i) cNat)

/-- Simulated honest signer replies `(i, cp, (u_i + e_i * ρ_i) % q)` without secret shares. -/
@[expose] def frostSimReplies (d : F.Desc) (corrupt : List ℕ)
    (commitsB : List (ℕ × FROSTCommitWord)) (simNonces : List (ℕ × ℕ × ℕ))
    (rhoNats : List ℕ) : List FROSTShareReply :=
  ((commitsB.zip rhoNats).filter fun ((i, _), _) => !corrupt.contains i).map fun ((i, cp), rho) =>
    (simNonces.lookup i).elim ⟨i, cp, []⟩ fun ue =>
      ⟨i, cp, ((ue.1 + ue.2 * rho) % F.order d).bits⟩

private noncomputable def frostRealUnifTail (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (width : ℕ) (pk : List Bool) (corrupt shares : List ℕ)
    (req : FROSTSignReq) (honestNonces : List (ℕ × ℕ × ℕ))
    (ro : List (List Bool × BitString width)) :
    PMF ((List Bool × List (List Bool × BitString width)) × Bool) :=
  let commitsB := F.frostSessionCommitsB d req.quorum corrupt req.corruptCommits honestNonces
  (ProbOracleComp.runWith (frostLazyROM width) (req.quorum.mapM fun i =>
    List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk i req.msg commitsB))
    ro).bind fun (rhoBits, roBind) =>
  let rhoNats := rhoBits.map ofBits
  let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
  let sigPt := F.frostSigPayload d R pk req.msg
  let hit := (roBind.lookup sigPt).isSome
  (frostLazyROM width ((), sigPt) roBind).map fun (cBits, ro') =>
    let replies := F.frostSessionReplies d req.quorum corrupt shares commitsB honestNonces
      rhoNats (ofBits (cBits.take width))
    ((encSilentOption (encList encFROSTShareReply) (some replies), ro'), hit)

private noncomputable def frostRealUnifSignStep (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool)
    (corrupt shares : List ℕ) (reqWord : List Bool)
    (ro : List (List Bool × BitString width)) :
    PMF ((List Bool × List (List Bool × BitString width)) × Bool) :=
  let req := decFROSTSignReq.decode reqWord
  if frostQuorumValid parties threshold req.quorum &&
      F.frostCorruptCommitsValid isElem d corrupt req.quorum req.corruptCommits then
    haveI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    let honest := req.quorum.filter fun i => !corrupt.contains i
    (sampleNoncesUnif (F.order d) honest).bind fun honestNonces =>
      F.frostRealUnifTail isElem d width pk corrupt shares req honestNonces ro
  else
    PMF.pure ((encSilentOption (encList encFROSTShareReply) none, ro), false)

private noncomputable def frostRealUnifHandler (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool)
    (corrupt shares : List ℕ) :
    Bool × List Bool →
      StateT (List (List Bool × BitString width) × List (List Bool)) PMF (List Bool)
  | (false, reqWord), (ro, msgs) =>
    let req := decFROSTSignReq.decode reqWord
    let valid := frostQuorumValid parties threshold req.quorum &&
      F.frostCorruptCommitsValid isElem d corrupt req.quorum req.corruptCommits
    let msgs' := if valid then req.msg :: msgs else msgs
    ((F.frostRealUnifSignStep isElem d parties threshold width pk corrupt shares reqWord ro).map
      Prod.fst).map fun (ans, ro') => (ans, (ro', msgs'))
  | (true, w), (ro, msgs) =>
    (frostLazyROM width ((), w) ro).map fun (ans, ro') => (ans, (ro', msgs))

private noncomputable def frostRealUnifFlag (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool)
    (corrupt shares : List ℕ) :
    Bool × List Bool →
      StateT ((List (List Bool × BitString width) × List (List Bool)) × Bool) PMF (List Bool)
  | (false, reqWord), ((ro, msgs), flag) =>
    let req := decFROSTSignReq.decode reqWord
    let valid := frostQuorumValid parties threshold req.quorum &&
      F.frostCorruptCommitsValid isElem d corrupt req.quorum req.corruptCommits
    let msgs' := if valid then req.msg :: msgs else msgs
    (F.frostRealUnifSignStep isElem d parties threshold width pk corrupt shares reqWord ro).map
      fun ((ans, ro'), hit) => (ans, ((ro', msgs'), flag || hit))
  | (true, w), ((ro, msgs), flag) =>
    (frostLazyROM width ((), w) ro).map fun (ans, ro') => (ans, ((ro', msgs), flag))

/-- Tail of one simulated signing-oracle call given presampled challenge `cSim` and nonces. -/
@[expose] noncomputable def frostSimUnifTail (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) (req : FROSTSignReq) (cSim : BitString width)
    (simNonces : List (ℕ × ℕ × ℕ)) (ro : List (List Bool × BitString width)) :
    PMF ((List Bool × List (List Bool × BitString width)) × Bool) :=
  let commitsB := F.frostSimCommitsB d req.quorum corrupt vks req.corruptCommits simNonces
    (ofBits (List.ofFn cSim))
  (ProbOracleComp.runWith (frostLazyROM width) (req.quorum.mapM fun i =>
    List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk i req.msg commitsB))
    ro).map fun (rhoBits, roBind) =>
  let rhoNats := rhoBits.map ofBits
  let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
  let sigPt := F.frostSigPayload d R pk req.msg
  let hit := (roBind.lookup sigPt).isSome
  let ro' := if hit then roBind else (sigPt, cSim) :: roBind
  let replies := F.frostSimReplies d corrupt commitsB simNonces rhoNats
  ((encSilentOption (encList encFROSTShareReply) (some replies), ro'), hit)

/-- One simulated signing-oracle step with exact uniform nonces and challenge. -/
@[expose] noncomputable def frostSimUnifSignStep (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) (reqWord : List Bool)
    (ro : List (List Bool × BitString width)) :
    PMF ((List Bool × List (List Bool × BitString width)) × Bool) :=
  let req := decFROSTSignReq.decode reqWord
  if frostQuorumValid parties threshold req.quorum &&
      F.frostCorruptCommitsValid isElem d corrupt req.quorum req.corruptCommits then
    haveI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    let honest := req.quorum.filter fun i => !corrupt.contains i
    (PMF.uniformOfFintype (BitString width)).bind fun cSim =>
      (sampleNoncesUnif (F.order d) honest).bind fun simNonces =>
        F.frostSimUnifTail isElem d width pk vks corrupt req cSim simNonces ro
  else
    PMF.pure ((encSilentOption (encList encFROSTShareReply) none, ro), false)

/-- Combined simulated signing and lazy-ROM oracle handler for the FROST reduction. -/
@[expose] noncomputable def frostSimUnifHandler (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) :
    Bool × List Bool →
      StateT (List (List Bool × BitString width) × List (List Bool)) PMF (List Bool)
  | (false, reqWord), (ro, msgs) =>
    let req := decFROSTSignReq.decode reqWord
    let valid := frostQuorumValid parties threshold req.quorum &&
      F.frostCorruptCommitsValid isElem d corrupt req.quorum req.corruptCommits
    let msgs' := if valid then req.msg :: msgs else msgs
    ((F.frostSimUnifSignStep isElem d parties threshold width pk vks corrupt reqWord ro).map
      Prod.fst).map fun (ans, ro') => (ans, (ro', msgs'))
  | (true, w), (ro, msgs) =>
    (frostLazyROM width ((), w) ro).map fun (ans, ro') => (ans, (ro', msgs))

private noncomputable def frostSimUnifFlag (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) :
    Bool × List Bool →
      StateT ((List (List Bool × BitString width) × List (List Bool)) × Bool) PMF (List Bool)
  | (false, reqWord), ((ro, msgs), flag) =>
    let req := decFROSTSignReq.decode reqWord
    let valid := frostQuorumValid parties threshold req.quorum &&
      F.frostCorruptCommitsValid isElem d corrupt req.quorum req.corruptCommits
    let msgs' := if valid then req.msg :: msgs else msgs
    (F.frostSimUnifSignStep isElem d parties threshold width pk vks corrupt reqWord ro).map
      fun ((ans, ro'), hit) => (ans, ((ro', msgs'), flag || hit))
  | (true, w), ((ro, msgs), flag) =>
    (frostLazyROM width ((), w) ro).map fun (ans, ro') => (ans, ((ro', msgs), flag))

private theorem frostSignSession_runWith_tail (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (width : ℕ) (pk : List Bool)
    (corrupt shares : List ℕ) (req : FROSTSignReq) (honestNonces : List (ℕ × ℕ × ℕ))
    (ro : List (List Bool × BitString width)) :
    ProbOracleComp.runWith (frostLazyROM width) (do
      let commitsB := F.frostSessionCommitsB d req.quorum corrupt req.corruptCommits honestNonces
      let rhoBits ← req.quorum.mapM fun i =>
        List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk i req.msg commitsB)
      let rhoNats := rhoBits.map ofBits
      let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
      let cBits ← List.take width <$> ProbOracleComp.query ((), F.frostSigPayload d R pk req.msg)
      let replies := F.frostSessionReplies d req.quorum corrupt shares commitsB honestNonces
        rhoNats (ofBits cBits)
      return encSilentOption (encList encFROSTShareReply) (some replies)) ro =
      (F.frostRealUnifTail isElem d width pk corrupt shares req honestNonces ro).map Prod.fst := by
  simp only [frostRealUnifTail, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
    Function.comp_def, PMF.map_comp]
  rfl

private theorem closeTo_frostGameHandler_realUnif (isElem : F.Desc × List Bool → Bool)
    (n : ℕ) (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool)
    (corrupt shares : List ℕ) {prog : WordOracleComp Bool (List Bool × List Bool)}
    {B : ℕ} (hB : prog.IsQueryBounded B) :
    CloseTo
      (ProbOracleComp.runWith (F.frostGameHandler isElem n d parties threshold width pk
        corrupt shares) prog ([], []))
      (ProbOracleComp.runWith (F.frostRealUnifHandler isElem d parties threshold width pk
        corrupt shares) prog ([], []))
      (B * (((2 * parties : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) : ℝ≥0)) := by
  refine closeTo_probRunWith
    (F.frostGameHandler isElem n d parties threshold width pk corrupt shares)
    (F.frostRealUnifHandler isElem d parties threshold width pk corrupt shares)
    hB (fun q s => ?_) ([], [])
  rcases q with ⟨b, reqWord⟩
  rcases s with ⟨ro, msgs⟩
  cases b
  · dsimp only [frostGameHandler, frostRealUnifHandler, frostRealUnifSignStep, frostSignSession]
    split_ifs with hv
    · have hq := (frostQuorumValid_iff parties threshold (decFROSTSignReq.decode reqWord).quorum).mp
        (Bool.and_eq_true_iff.mp hv).1
      have hlen : ((decFROSTSignReq.decode reqWord).quorum.filter fun i =>
          !corrupt.contains i).length ≤ parties :=
        (List.length_filter_le _ _).trans hq.2.2.2
      have hc := closeTo_sampleNonces_unif F n d
        ((decFROSTSignReq.decode reqWord).quorum.filter fun i => !corrupt.contains i)
      have hc' := hc.mono (show (((((2 * ((decFROSTSignReq.decode reqWord).quorum.filter fun i =>
          !corrupt.contains i).length : ℕ) : ℝ≥0) / 2 ^ n) : ℝ≥0) : ℝ≥0∞) ≤
          ((((2 * parties : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) by
        exact_mod_cast div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.mul_le_mul_left 2 hlen) (by positivity))
      rw [ProbOracleComp.runWith_sample_bind]
      have hrhs : PMF.map (fun x => (x.1, x.2, (decFROSTSignReq.decode reqWord).msg :: msgs))
          (PMF.map Prod.fst ((sampleNoncesUnif (F.order d)
            ((decFROSTSignReq.decode reqWord).quorum.filter fun i => !corrupt.contains i)).bind
            fun honestNonces =>
              F.frostRealUnifTail isElem d width pk corrupt shares
                (decFROSTSignReq.decode reqWord) honestNonces ro)) =
          PMF.map (fun x => (x.1, x.2, (decFROSTSignReq.decode reqWord).msg :: msgs))
            ((sampleNoncesUnif (F.order d)
              ((decFROSTSignReq.decode reqWord).quorum.filter fun i => !corrupt.contains i)).bind
              fun honestNonces =>
              ProbOracleComp.runWith (frostLazyROM width) (do
                let commitsB := F.frostSessionCommitsB d
                  (decFROSTSignReq.decode reqWord).quorum corrupt
                  (decFROSTSignReq.decode reqWord).corruptCommits honestNonces
                let rhoBits ← (decFROSTSignReq.decode reqWord).quorum.mapM fun i =>
                  List.take width <$> ProbOracleComp.query
                    ((), F.frostBindPayload d pk i (decFROSTSignReq.decode reqWord).msg commitsB)
                let rhoNats := rhoBits.map ofBits
                let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
                let cBits ← List.take width <$> ProbOracleComp.query
                  ((), F.frostSigPayload d R pk (decFROSTSignReq.decode reqWord).msg)
                let replies := F.frostSessionReplies d (decFROSTSignReq.decode reqWord).quorum
                  corrupt shares commitsB honestNonces rhoNats (ofBits cBits)
                return encSilentOption (encList encFROSTShareReply) (some replies)) ro) := by
        rw [PMF.map_bind]
        exact congrArg (PMF.map _) (congrArg _ (funext fun hN =>
          (frostSignSession_runWith_tail F isElem d width pk corrupt shares _ hN ro).symm))
      rw [hrhs]
      exact (hc'.bind_left _).map _
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
  · dsimp only [frostGameHandler, frostRealUnifHandler]
    exact (CloseTo.refl _).mono zero_le

private theorem lookup_map_triple_snd {α β γ : Type*} [BEq α] [LawfulBEq α]
    (l : List (α × β × γ)) (f : α × β × γ → β × γ) (i : α) :
    (l.map fun p => (p.1, f p)).lookup i =
      (l.lookup i).map fun de => f (i, de) := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨p₁, p₂, p₃⟩
    simp only [List.map_cons, List.lookup_cons]
    by_cases hi : (i == p₁)
    · have hpi : p₁ = i := (beq_iff_eq.mp hi).symm
      subst hpi
      simp
    · simp [Bool.eq_false_iff.mpr hi, ih]

private theorem frostSimCommitPair_shift (d : F.Desc) (s dN eN lam cNat : ℕ) :
    let q := F.order d
    have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
    let uN := ((dN : ZMod q) + (cNat : ZMod q) * (lam : ZMod q) * (s : ZMod q)).val
    F.frostSimCommitPair d (F.encode d ((s : ZMod q) • F.generator d)) uN eN lam cNat =
      F.frostCommitPair d dN eN := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  intro q uN
  dsimp only [q, uN]
  rw [F.frostSimCommitPair_encode, F.frostCommitPair_encode]
  dsimp only [simShareTranscript, commitNonces]
  congr 1
  simp only [ZMod.natCast_zmod_val, zero_smul, sub_zero, add_smul, mul_smul,
    add_sub_cancel_right]

private theorem frostSimCommitsB_shift (d : F.Desc) {parties : ℕ}
    (quorum corrupt : List ℕ) (vks : List (List Bool)) (shares : List ℕ)
    (cc : List (ℕ × FROSTCommitWord)) (pairs : List (ℕ × ℕ × ℕ)) (cNat : ℕ)
    (hq : ∀ i ∈ quorum, i < parties)
    (hvks : ∀ i < parties,
      vks.getD i [] = F.encode d ((shares.getD i 0 : ZMod (F.order d)) • F.generator d)) :
    let q := F.order d
    have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
    let shifted := pairs.map fun p =>
      (p.1, ((p.2.1 : ZMod q) +
        (cNat : ZMod q) * (frostLagrangeWeight q quorum p.1 : ZMod q) *
          (shares.getD p.1 0 : ZMod q)).val, p.2.2)
    F.frostSimCommitsB d quorum corrupt vks cc shifted cNat =
      F.frostSessionCommitsB d quorum corrupt cc pairs := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  unfold frostSimCommitsB frostSessionCommitsB
  refine List.map_congr_left fun i hi => ?_
  by_cases hc : corrupt.contains i
  · simp only [hc, ↓reduceIte]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [lookup_map_triple_snd]
    cases hl : pairs.lookup i with
    | none => simp
    | some de =>
      simp only [Option.map_some, Option.elim_some]
      rw [hvks i (hq i hi), frostSimCommitPair_shift]

private theorem frostSimReplies_shift (d : F.Desc) (quorum corrupt shares : List ℕ)
    (commitsB : List (ℕ × FROSTCommitWord)) (pairs : List (ℕ × ℕ × ℕ))
    (rhoNats : List ℕ) (cNat : ℕ) :
    let q := F.order d
    have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
    let shifted := pairs.map fun p =>
      (p.1, ((p.2.1 : ZMod q) +
        (cNat : ZMod q) * (frostLagrangeWeight q quorum p.1 : ZMod q) *
          (shares.getD p.1 0 : ZMod q)).val, p.2.2)
    F.frostSimReplies d corrupt commitsB shifted rhoNats =
      F.frostSessionReplies d quorum corrupt shares commitsB pairs rhoNats cNat := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  unfold frostSimReplies frostSessionReplies
  refine List.map_congr_left fun p _ => ?_
  rcases p with ⟨⟨i, cp⟩, rho⟩
  dsimp only
  rw [lookup_map_triple_snd]
  cases hl : pairs.lookup i with
  | none => simp
  | some de =>
    simp only [Option.map_some, Option.elim_some, frostPartialSignWord, frostPartialSignScalar]
    congr 2
    rw [← ZMod.val_natCast (n := F.order d) (_ + de.2 * rho),
      ← ZMod.val_natCast (n := F.order d) (de.1 + de.2 * rho + _)]
    congr 1
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    ring

private theorem simUnifSignStep_comm_eq (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (hnz : NeZero (F.order d))
    (parties : ℕ) (pk : List Bool) (vks : List (List Bool)) (corrupt shares : List ℕ)
    (req : FROSTSignReq) (hq : ∀ i ∈ req.quorum, i < parties)
    (hvks : ∀ i < parties,
      vks.getD i [] = F.encode d ((shares.getD i 0 : ZMod (F.order d)) • F.generator d))
    (width : ℕ) (ro : List (List Bool × BitString width)) :
    ((PMF.uniformOfFintype (BitString width)).bind fun cSim =>
      (sampleNoncesUnif (F.order d) (req.quorum.filter fun i => !corrupt.contains i)).bind
        fun simNonces =>
      F.frostSimUnifTail isElem d width pk vks corrupt req cSim simNonces ro) =
      (sampleNoncesUnif (F.order d) (req.quorum.filter fun i => !corrupt.contains i)).bind
        fun honestNonces =>
      (ProbOracleComp.runWith (frostLazyROM width) (req.quorum.mapM fun i =>
        List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk i req.msg
          (F.frostSessionCommitsB d req.quorum corrupt req.corruptCommits honestNonces))) ro).bind
        fun (rhoBits, roBind) =>
      (PMF.uniformOfFintype (BitString width)).map fun cSim =>
        let commitsB := F.frostSessionCommitsB d req.quorum corrupt req.corruptCommits honestNonces
        let rhoNats := rhoBits.map ofBits
        let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
        let sigPt := F.frostSigPayload d R pk req.msg
        let hit := (roBind.lookup sigPt).isSome
        let ro'' := if hit then roBind else (sigPt, cSim) :: roBind
        let replies := F.frostSessionReplies d req.quorum corrupt shares
          commitsB honestNonces rhoNats (ofBits (List.ofFn cSim))
        ((encSilentOption (encList encFROSTShareReply) (some replies), ro''), hit) := by
  conv_lhs =>
    arg 2; ext cSim
    rw [← sampleNoncesUnif_shift (fun i =>
      (ofBits (List.ofFn cSim) : ZMod (F.order d)) *
        (frostLagrangeWeight (F.order d) req.quorum i : ZMod (F.order d)) *
        (shares.getD i 0 : ZMod (F.order d)))]
  have hbody : ∀ cSim : BitString width, ∀ honestNonces : List (ℕ × ℕ × ℕ),
      F.frostSimUnifTail isElem d width pk vks corrupt req cSim
        (honestNonces.map fun p => (p.1, ((p.2.1 : ZMod (F.order d)) +
          (ofBits (List.ofFn cSim) : ZMod (F.order d)) *
            (frostLagrangeWeight (F.order d) req.quorum p.1 : ZMod (F.order d)) *
            (shares.getD p.1 0 : ZMod (F.order d))).val, p.2.2)) ro =
      (ProbOracleComp.runWith (frostLazyROM width) (req.quorum.mapM fun i =>
        List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk i req.msg
          (F.frostSessionCommitsB d req.quorum corrupt req.corruptCommits honestNonces))) ro).map
        fun (rhoBits, roBind) =>
        let commitsB := F.frostSessionCommitsB d req.quorum corrupt req.corruptCommits honestNonces
        let rhoNats := rhoBits.map ofBits
        let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
        let sigPt := F.frostSigPayload d R pk req.msg
        let hit := (roBind.lookup sigPt).isSome
        let ro'' := if hit then roBind else (sigPt, cSim) :: roBind
        let replies := F.frostSessionReplies d req.quorum corrupt shares commitsB honestNonces
          rhoNats (ofBits (List.ofFn cSim))
        ((encSilentOption (encList encFROSTShareReply) (some replies), ro''), hit) := by
    intro cSim honestNonces
    simp only [frostSimUnifTail, frostSimCommitsB_shift F d _ corrupt vks shares _ _ _
      hq hvks, frostSimReplies_shift]
  simp_rw [hbody]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun honestNonces => ?_)
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun (rhoBits, roBind) => ?_)
  dsimp only [Function.comp_def]

private theorem realUnifSignStep_eq_simUnifSignStep_of_good
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) (parties threshold width : ℕ)
    (pk : List Bool) (vks : List (List Bool)) (corrupt shares : List ℕ)
    (hvks : ∀ i < parties,
      vks.getD i [] = F.encode d ((shares.getD i 0 : ZMod (F.order d)) • F.generator d))
    (reqWord : List Bool) (ro : List (List Bool × BitString width))
    (ans : List Bool) (ro' : List (List Bool × BitString width)) :
    F.frostRealUnifSignStep isElem d parties threshold width pk corrupt shares reqWord ro
        ((ans, ro'), false) =
      F.frostSimUnifSignStep isElem d parties threshold width pk vks corrupt reqWord ro
        ((ans, ro'), false) := by
  have hnz : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  dsimp only [frostRealUnifSignStep, frostSimUnifSignStep]
  split_ifs with hv
  · have hq := (frostQuorumValid_iff parties threshold (decFROSTSignReq.decode reqWord).quorum).mp
      (Bool.and_eq_true_iff.mp hv).1
    rw [simUnifSignStep_comm_eq F isElem d hnz parties pk vks corrupt shares _ hq.2.1 hvks]
    simp only [frostRealUnifTail, PMF.bind_apply]
    refine tsum_congr fun honestNonces => congrArg (_ * ·) (tsum_congr fun (rhoBits, roBind) => ?_)
    refine congrArg (_ * ·) ?_
    set sigPt := F.frostSigPayload d (F.frostGroupCommitWord isElem d
      (((F.frostSessionCommitsB d (decFROSTSignReq.decode reqWord).quorum corrupt
        (decFROSTSignReq.decode reqWord).corruptCommits honestNonces).map Prod.snd).zip
        (rhoBits.map ofBits))) pk (decFROSTSignReq.decode reqWord).msg
    dsimp only [frostLazyROM]
    cases hl : roBind.lookup sigPt with
    | some cOld => simp
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, PMF.map_comp,
        Function.comp_def]
      refine congrArg
        (fun f : BitString width → ℝ≥0∞ => ∑' c, PMF.uniformOfFintype (BitString width) c * f c)
        (funext fun cSim => ?_)
      simp [List.take_of_length_le (Nat.le_of_eq (List.length_ofFn (f := cSim)))]
  · rfl

private theorem realUnifFlag_eq_simUnifFlag_of_good
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) (parties threshold width : ℕ)
    (pk : List Bool) (vks : List (List Bool)) (corrupt shares : List ℕ)
    (hvks : ∀ i < parties,
      vks.getD i [] = F.encode d ((shares.getD i 0 : ZMod (F.order d)) • F.generator d)) :
    ∀ q ro msgs ans ro' msgs',
      F.frostRealUnifFlag isElem d parties threshold width pk corrupt shares q
          ((ro, msgs), false) (ans, ((ro', msgs'), false)) =
        F.frostSimUnifFlag isElem d parties threshold width pk vks corrupt q
          ((ro, msgs), false) (ans, ((ro', msgs'), false)) := by
  rintro ⟨b, w⟩ ro msgs ans ro' msgs'
  cases b
  · dsimp only [frostRealUnifFlag, frostSimUnifFlag]
    simp only [Bool.false_or, PMF.map_apply]
    refine tsum_congr fun ((a, r), hit) => ?_
    cases hit
    · rw [realUnifSignStep_eq_simUnifSignStep_of_good F isElem d parties threshold width pk vks
        corrupt shares hvks w ro a r]
    · simp
  · rfl

private noncomputable def sampleBindVecs (width : ℕ) : ℕ → PMF (List (BitString width))
  | 0 => PMF.pure []
  | m + 1 =>
    (PMF.uniformOfFintype (BitString width)).bind fun c =>
      (sampleBindVecs width m).map fun cs => c :: cs

private theorem lookup_reverse_zip_add {α β : Type*} [BEq α] [LawfulBEq α] :
    ∀ (ro : List (α × β)) (w : α) (pts : List α) (cs : List β), w ∉ pts →
      ((pts.zip cs).reverse ++ ro).lookup w = ro.lookup w
  | ro, _, [], _, _ => by simp
  | ro, _, _, [], _ => by simp
  | ro, w, p :: pts, c :: cs, hnot => by
    have hp : w ≠ p := fun h => hnot (h ▸ List.mem_cons_self)
    have hrest : w ∉ pts := fun h => hnot (List.mem_cons_of_mem _ h)
    have hneq : (w == p) = false := beq_eq_false_iff_ne.mpr hp
    simp only [List.zip_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [lookup_reverse_zip_add ((p, c) :: ro) w pts cs hrest, List.lookup_cons, hneq]

private theorem runWith_frostLazyROM_mapM_fresh (width : ℕ)
    (ro : List (List Bool × BitString width)) :
    ∀ (pts : List (List Bool)), pts.Nodup → (∀ w ∈ pts, ro.lookup w = none) →
      ProbOracleComp.runWith (frostLazyROM width)
        (pts.mapM fun w => List.take width <$> ProbOracleComp.query ((), w)) ro =
        (sampleBindVecs width pts.length).map fun cs =>
          (cs.map List.ofFn, (pts.zip cs).reverse ++ ro)
  | [], _, _ => by simp [sampleBindVecs, ProbOracleComp.runWith_pure]
  | w :: rest, hnod, hfresh => by
    have hw : ro.lookup w = none := hfresh w List.mem_cons_self
    have hwnot : w ∉ rest := (List.nodup_cons.mp hnod).1
    have hrest_nod : rest.Nodup := (List.nodup_cons.mp hnod).2
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, frostLazyROM, hw, PMF.map_bind, PMF.bind_map,
      Function.comp_def, Prod.map_snd, id_eq, sampleBindVecs, List.length_cons]
    refine congrArg _ (funext fun c => ?_)
    have hfresh' : ∀ v ∈ rest, ((w, c) :: ro).lookup v = none := fun v hv => by
      have hvw : (v == w) = false := beq_eq_false_iff_ne.mpr fun h => hwnot (h ▸ hv)
      simp [List.lookup_cons, hvw, hfresh v (List.mem_cons_of_mem _ hv)]
    rw [runWith_frostLazyROM_mapM_fresh width ((w, c) :: ro) rest hrest_nod hfresh',
      PMF.bind_map, PMF.map_comp]
    change (sampleBindVecs width rest.length).bind _ =
      (sampleBindVecs width rest.length).bind (PMF.pure ∘ _)
    refine congrArg _ (funext fun cs => ?_)
    simp only [ProbOracleComp.runWith_pure, Function.comp_apply, Prod.map_fst,
      List.take_of_length_le (by simp : (List.ofFn c).length ≤ width),
      List.zip_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.map_cons]

private theorem toOuterMeasure_filter_le {α : Type*} [Fintype α] [Nonempty α]
    (p : α → Prop) [DecidablePred p] {M : ℕ} (hM : (Finset.univ.filter p).card ≤ M) :
    (PMF.uniformOfFintype α).toOuterMeasure {a | p a} ≤ (M : ℝ≥0∞) / Fintype.card α := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum : (∑ a : α, Set.indicator {x | p x} (fun a => PMF.uniformOfFintype α a) a) =
      ((Finset.univ.filter p).card : ℝ≥0∞) / Fintype.card α := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hM) _

private theorem commitsB_inj_on_head (d : F.Desc) (quorum corrupt : List ℕ)
    (cc : List (ℕ × FROSTCommitWord)) (restN : List (ℕ × ℕ × ℕ)) {hIdx : ℕ}
    (hh : hIdx ∈ quorum) (hnc : corrupt.contains hIdx = false) (e_h : ZMod (F.order d)) :
    Function.Injective fun d_h : ZMod (F.order d) =>
      F.frostSessionCommitsB d quorum corrupt cc ((hIdx, d_h.val, e_h.val) :: restN) := by
  intro d₁ d₂ heq
  obtain ⟨pos, hpos, hquor⟩ := List.mem_iff_getElem.mp hh
  have hget := congrArg (fun l => l.getD pos (0, ⟨[], []⟩)) heq
  simp only [frostSessionCommitsB, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hpos, Option.map_some, Option.getD_some, hquor, hnc,
    Bool.false_eq_true, ↓reduceIte, List.lookup_cons, beq_self_eq_true, Option.elim_some,
    Prod.mk.injEq, F.frostCommitPair_encode, ZMod.natCast_zmod_val] at hget
  have hD : (commitNonces (F.generator d) ⟨d₁, e_h⟩).D =
      (commitNonces (F.generator d) ⟨d₂, e_h⟩).D :=
    (F.encode_injective d) (congrArg FROSTCommitWord.D hget.2)
  exact F.smul_generator_injective d hD

private theorem sampleNoncesUnif_lookup (q : ℕ) [NeZero q] :
    ∀ {l : List ℕ} {nonces : List (ℕ × ℕ × ℕ)},
      nonces ∈ (sampleNoncesUnif q l).support → ∀ i ∈ l, ∃ de, nonces.lookup i = some de
  | [], _, _, i, hi => by simp at hi
  | a :: rest, _, hmem, i, hi => by
    supp_cases hmem [sampleNoncesUnif]
    rename_i dZ eZ xs hxs
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact ⟨(dZ.val, eZ.val), by simp⟩
    · by_cases hia : i == a
      · have heq : i = a := beq_iff_eq.mp hia
        subst heq
        exact ⟨(dZ.val, eZ.val), by simp⟩
      · obtain ⟨de, hde⟩ := sampleNoncesUnif_lookup q hxs i hi
        exact ⟨de, by simp [List.lookup_cons, hia, hde]⟩

private theorem sampleBindVecs_length (width : ℕ) :
    ∀ {m : ℕ} {cs : List (BitString width)}, cs ∈ (sampleBindVecs width m).support → cs.length = m
  | 0, cs, h => by simp [sampleBindVecs] at h; simp [h]
  | m + 1, cs, h => by
    supp_cases h [sampleBindVecs]
    rename_i c rest hrest
    simp [sampleBindVecs_length width hrest]

private theorem sum_zip_commitItem {d : F.Desc} (e_h : ZMod (F.order d))
    (cp₀ : ℕ → CommitPair (F.Carrier d)) (hIdx : ℕ) :
    ∀ (l rhos : List ℕ), l.Nodup → rhos.length = l.length →
      (hIdx ∈ l → ∃ R_rest : F.Carrier d, ∀ d_h : ZMod (F.order d),
        ((l.zip rhos).map fun p => boundCommit
          (if p.1 = hIdx then ⟨d_h • F.generator d, e_h • F.generator d⟩ else cp₀ p.1)
          (p.2 : ZMod (F.order d))).sum = d_h • F.generator d + R_rest) ∧
      (hIdx ∉ l → ∃ R_rest : F.Carrier d, ∀ d_h : ZMod (F.order d),
        ((l.zip rhos).map fun p => boundCommit
          (if p.1 = hIdx then ⟨d_h • F.generator d, e_h • F.generator d⟩ else cp₀ p.1)
          (p.2 : ZMod (F.order d))).sum = R_rest)
  | [], [], _, _ => ⟨fun h => absurd h List.not_mem_nil, fun _ => ⟨0, fun _ => rfl⟩⟩
  | _ :: _, [], _, hlen => by simp at hlen
  | [], _ :: _, _, hlen => by simp at hlen
  | a :: l', r :: rhos', hnod, hlen => by
    have hanot : a ∉ l' := (List.nodup_cons.mp hnod).1
    have ih := sum_zip_commitItem e_h cp₀ hIdx l' rhos' (List.nodup_cons.mp hnod).2
      (by simpa using hlen)
    constructor
    · intro hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hm'
      · obtain ⟨R_t, hRt⟩ := ih.2 hanot
        refine ⟨(r : ZMod (F.order d)) • (e_h • F.generator d) + R_t, fun d_h => ?_⟩
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ↓reduceIte]
        rw [hRt d_h]
        dsimp only [boundCommit]
        abel_nf
      · have hne : a ≠ hIdx := fun h => hanot (h ▸ hm')
        obtain ⟨R_t, hRt⟩ := ih.1 hm'
        refine ⟨boundCommit (cp₀ a) (r : ZMod (F.order d)) + R_t, fun d_h => ?_⟩
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons,
          ite_eq_right fun h => absurd h hne]
        rw [hRt d_h]
        abel_nf
    · intro hnot
      have hne : a ≠ hIdx := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot' : hIdx ∉ l' := fun h => hnot (List.mem_cons_of_mem _ h)
      obtain ⟨R_t, hRt⟩ := ih.2 hnot'
      refine ⟨boundCommit (cp₀ a) (r : ZMod (F.order d)) + R_t, fun d_h => ?_⟩
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons,
        ite_eq_right fun h => absurd h hne]
      rw [hRt d_h]

private theorem groupCommit_head_pair_of_ne {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (quorum corrupt : List ℕ) (cc : List (ℕ × FROSTCommitWord))
    (restN : List (ℕ × ℕ × ℕ)) {hIdx : ℕ}
    (hcor : F.frostCorruptCommitsValid isElem d corrupt quorum cc = true)
    (hrest : ∀ i ∈ quorum, corrupt.contains i = false → i ≠ hIdx → ∃ de, restN.lookup i = some de) :
    ∀ i ∈ quorum, i ≠ hIdx → ∃ cp : CommitPair (F.Carrier d),
      (if corrupt.contains i then frostLookupCommit cc i
       else (restN.lookup i).elim ⟨[], []⟩ fun de => F.frostCommitPair d de.1 de.2) =
        ⟨F.encode d cp.D, F.encode d cp.E⟩ := by
  intro i hi hne
  by_cases hc : corrupt.contains i
  · simp only [hc, ↓reduceIte]
    rw [frostCorruptCommitsValid, List.all_eq_true] at hcor
    have hi_c := hcor i hi
    simp only [hc, ↓reduceIte] at hi_c
    cases hlk : cc.lookup i with
    | none => simp [hlk] at hi_c
    | some cp =>
      simp only [hlk, Bool.and_eq_true] at hi_c
      obtain ⟨D, hD⟩ := (hmem _ _).mp hi_c.1
      obtain ⟨E, hE⟩ := (hmem _ _).mp hi_c.2
      exact ⟨⟨D, E⟩, by simp [frostLookupCommit, hlk, hD, hE]⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨de, hde⟩ := hrest i hi (Bool.eq_false_iff.mpr hc) hne
    rw [hde, Option.elim_some]
    exact ⟨⟨(de.1 : ZMod (F.order d)) • F.generator d,
      (de.2 : ZMod (F.order d)) • F.generator d⟩,
      by simp [F.frostCommitPair_encode, commitNonces]⟩

private theorem groupCommit_head_entry_eq (d : F.Desc) (corrupt : List ℕ)
    (cc : List (ℕ × FROSTCommitWord)) (restN : List (ℕ × ℕ × ℕ)) {hIdx : ℕ}
    (hnc : corrupt.contains hIdx = false) (e_h d_h : ZMod (F.order d))
    (cp : CommitPair (F.Carrier d)) (i : ℕ)
    (hcp : i ≠ hIdx →
      (if corrupt.contains i then frostLookupCommit cc i
       else (restN.lookup i).elim ⟨[], []⟩ fun de => F.frostCommitPair d de.1 de.2) =
        ⟨F.encode d cp.D, F.encode d cp.E⟩) :
    (if corrupt.contains i then (i, frostLookupCommit cc i)
     else (((hIdx, d_h.val, e_h.val) :: restN).lookup i).elim (i, ⟨[], []⟩)
       fun de => (i, F.frostCommitPair d de.1 de.2)).2 =
      let c := if i = hIdx then ⟨d_h • F.generator d, e_h • F.generator d⟩ else cp
      ⟨F.encode d c.D, F.encode d c.E⟩ := by
  by_cases hih : i = hIdx
  · subst hih
    simp only [hnc, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, beq_self_eq_true,
      Option.elim_some, F.frostCommitPair_encode, commitNonces, ZMod.natCast_zmod_val]
  · simp only [ite_eq_right fun h => absurd h hih]
    rw [← hcp hih]
    by_cases hc : corrupt.contains i
    · simp only [hc, ↓reduceIte]
    · have hcf : corrupt.contains i = false := Bool.eq_false_iff.mpr hc
      have hne_b : (i == hIdx) = false := beq_eq_false_iff_ne.mpr hih
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, hne_b]
      cases restN.lookup i <;> rfl

private theorem groupCommit_eval_of_head {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (quorum corrupt : List ℕ) (cc : List (ℕ × FROSTCommitWord))
    (restN : List (ℕ × ℕ × ℕ)) {hIdx : ℕ} (hnod : quorum.Nodup)
    (hh : hIdx ∈ quorum) (hnc : corrupt.contains hIdx = false)
    (hcor : F.frostCorruptCommitsValid isElem d corrupt quorum cc = true)
    (hrest : ∀ i ∈ quorum, corrupt.contains i = false → i ≠ hIdx → ∃ de, restN.lookup i = some de)
    (e_h : ZMod (F.order d)) (rhoNats : List ℕ) (hrho : rhoNats.length = quorum.length) :
    ∃ R_rest : F.Carrier d, ∀ d_h : ZMod (F.order d),
      F.frostGroupCommitWord isElem d
        (((F.frostSessionCommitsB d quorum corrupt cc
          ((hIdx, d_h.val, e_h.val) :: restN)).map Prod.snd).zip rhoNats) =
        F.encode d (d_h • F.generator d + R_rest) := by
  classical
  have hpair := groupCommit_head_pair_of_ne F hmem d quorum corrupt cc restN hcor hrest
  let cp₀ : ℕ → CommitPair (F.Carrier d) := fun i =>
    if h : i ∈ quorum ∧ i ≠ hIdx then (hpair i h.1 h.2).choose else ⟨0, 0⟩
  obtain ⟨R_rest, hR⟩ := (sum_zip_commitItem F e_h cp₀ hIdx quorum rhoNats hnod hrho).1 hh
  refine ⟨R_rest, fun d_h => ?_⟩
  let item : ℕ → CommitPair (F.Carrier d) := fun i =>
    if i = hIdx then ⟨d_h • F.generator d, e_h • F.generator d⟩ else cp₀ i
  have hzip : ((F.frostSessionCommitsB d quorum corrupt cc
        ((hIdx, d_h.val, e_h.val) :: restN)).map Prod.snd).zip rhoNats =
      ((quorum.zip rhoNats).map fun p => (item p.1, p.2)).map
        fun q => (⟨F.encode d q.1.D, F.encode d q.1.E⟩, q.2) := by
    have hmap : ((quorum.zip rhoNats).map fun p => (item p.1, p.2)).map
          (fun q => ((⟨F.encode d q.1.D, F.encode d q.1.E⟩ : FROSTCommitWord), q.2)) =
        (quorum.map fun i => (⟨F.encode d (item i).D, F.encode d (item i).E⟩ : FROSTCommitWord)).zip
          rhoNats := by
      rw [List.map_map, List.zip_map_left]
      rfl
    rw [hmap]
    unfold frostSessionCommitsB
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    exact F.groupCommit_head_entry_eq d corrupt cc restN hnc e_h d_h (cp₀ i) i (fun hne => by
      dsimp only [cp₀]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hi, hne⟩)]
      exact (hpair i hi hne).choose_spec)
  rw [hzip, F.frostGroupCommitWord_encode hmem d
      ((quorum.zip rhoNats).map fun p => (item p.1, p.2)), List.map_map]
  simp only [Function.comp_def]
  rw [← hR d_h]

private theorem toOuterMeasure_bind_le_const {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (E : Set β) (C : ℝ≥0∞) (h : ∀ a ∈ μ.support, (f a).toOuterMeasure E ≤ C) :
    (μ.bind f).toOuterMeasure E ≤ C := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' a, μ a * (f a).toOuterMeasure E
      ≤ ∑' a, μ a * C := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ μ.support
        · exact mul_le_mul_of_nonneg_left (h a ha) zero_le
        · have h0 : μ a = 0 := (PMF.apply_eq_zero_iff _ _).mpr ha
          simp [h0]
    _ = C := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem exists_honest_head {parties threshold : ℕ} {quorum corrupt : List ℕ}
    (hq : frostQuorumValid parties threshold quorum = true)
    (hc : frostCorruptValid parties threshold corrupt = true) :
    ∃ hIdx rest, (quorum.filter fun i => !corrupt.contains i) = hIdx :: rest := by
  have hqv := (frostQuorumValid_iff parties threshold quorum).mp hq
  have hcv := (frostCorruptValid_iff parties threshold corrupt).mp hc
  have hne : (quorum.filter fun i => !corrupt.contains i) ≠ [] := by
    intro hem
    have hsub : quorum ⊆ corrupt := fun i hi => by
      by_contra hnot
      have hm : i ∈ quorum.filter fun j => !corrupt.contains j :=
        List.mem_filter.mpr ⟨hi, by simp [hnot]⟩
      rw [hem] at hm
      exact List.not_mem_nil hm
    have hle := Finset.card_le_card (Finset.subset_iff.mpr fun x hx =>
      List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
    rw [List.toFinset_card_of_nodup hqv.1, List.toFinset_card_of_nodup hcv.1] at hle
    omega
  exact List.exists_cons_of_ne_nil hne

private theorem card_bindHit_le {width : ℕ} {d : F.Desc} {quorum corrupt : List ℕ}
    {cc : List (ℕ × FROSTCommitWord)} {restN : List (ℕ × ℕ × ℕ)}
    {hIdx : ℕ} (hh : hIdx ∈ quorum) (hnc : corrupt.contains hIdx = false)
    (e_h : ZMod (F.order d)) (pk msg : List Bool)
    (ro : List (List Bool × BitString width)) :
    (Finset.univ.filter fun d_h : ZMod (F.order d) =>
      ∃ i ∈ quorum, (ro.lookup (F.frostBindPayload d pk i msg
        (F.frostSessionCommitsB d quorum corrupt cc
          ((hIdx, d_h.val, e_h.val) :: restN)))).isSome).card ≤ ro.length := by
  classical
  let f := fun d_h : ZMod (F.order d) =>
    F.frostSessionCommitsB d quorum corrupt cc ((hIdx, d_h.val, e_h.val) :: restN)
  have hinj := commitsB_inj_on_head F d quorum corrupt cc restN hh hnc e_h
  let witness : List Bool → ZMod (F.order d) := fun b =>
    if h : ∃ d_h : ZMod (F.order d), ∃ i ∈ quorum, b = F.frostBindPayload d pk i msg (f d_h)
    then h.choose else 0
  have hsub : (Finset.univ.filter fun d_h : ZMod (F.order d) =>
      ∃ i ∈ quorum, (ro.lookup (F.frostBindPayload d pk i msg (f d_h))).isSome) ⊆
      (ro.map Prod.fst).toFinset.image witness := by
    intro d_h hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨i, hi, his⟩ := hd
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
    have hmem_ro : F.frostBindPayload d pk i msg (f d_h) ∈ ro.map Prod.fst :=
      List.mem_map.mpr ⟨_, List.mem_of_lookup_eq_some hv, rfl⟩
    refine Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr hmem_ro, ?_⟩
    have hex : ∃ d' : ZMod (F.order d), ∃ i' ∈ quorum,
        F.frostBindPayload d pk i msg (f d_h) = F.frostBindPayload d pk i' msg (f d') :=
      ⟨d_h, i, hi, rfl⟩
    dsimp only [witness]
    simp only [hex, ↓reduceDIte]
    obtain ⟨i', _, hbeq⟩ := hex.choose_spec
    exact hinj (F.frostBindPayload_injective hbeq.symm).2.2.2.2
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
    ((List.toFinset_card_le _).trans (by simp))

private theorem sigCollision_outer_le {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (width : ℕ) (pk msg : List Bool) (quorum corrupt : List ℕ)
    (cc : List (ℕ × FROSTCommitWord)) (restN : List (ℕ × ℕ × ℕ)) {hIdx : ℕ}
    (hnod : quorum.Nodup) (hh : hIdx ∈ quorum) (hnc : corrupt.contains hIdx = false)
    (hcor : F.frostCorruptCommitsValid isElem d corrupt quorum cc = true)
    (hrest : ∀ i ∈ quorum, corrupt.contains i = false → i ≠ hIdx → ∃ de, restN.lookup i = some de)
    (e_h : ZMod (F.order d)) (cs : List (BitString width)) (hcs : cs.length = quorum.length)
    (ro : List (List Bool × BitString width)) :
    (PMF.uniformOfFintype (ZMod (F.order d))).toOuterMeasure {d_h |
      (ro.lookup (F.frostSigPayload d (F.frostGroupCommitWord isElem d
        (((F.frostSessionCommitsB d quorum corrupt cc
          ((hIdx, d_h.val, e_h.val) :: restN)).map Prod.snd).zip
            ((cs.map List.ofFn).map ofBits))) pk msg)).isSome} ≤
      (ro.length : ℝ≥0∞) / F.order d := by
  classical
  obtain ⟨R_rest, hR⟩ := groupCommit_eval_of_head F hmem d quorum corrupt cc restN
    hnod hh hnc hcor hrest e_h ((cs.map List.ofFn).map ofBits) (by simp [hcs])
  let gSig : ZMod (F.order d) → List Bool := fun d_h =>
    F.frostSigPayload d (F.encode d (d_h • F.generator d + R_rest)) pk msg
  have hinj : Function.Injective gSig := fun d₁ d₂ h =>
    F.smul_generator_injective d
      (add_right_cancel ((F.encode_injective d) (F.frostSigPayload_injective h).2.1))
  let witness : List Bool → ZMod (F.order d) := fun b =>
    if h : ∃ d_h, b = gSig d_h then h.choose else 0
  have hsub : (Finset.univ.filter fun d_h => (ro.lookup (gSig d_h)).isSome) ⊆
      (ro.map Prod.fst).toFinset.image witness := by
    intro d_h hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hd
    have hmem_ro : gSig d_h ∈ ro.map Prod.fst :=
      List.mem_map.mpr ⟨_, List.mem_of_lookup_eq_some hv, rfl⟩
    refine Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr hmem_ro, ?_⟩
    have hex : ∃ d', gSig d_h = gSig d' := ⟨d_h, rfl⟩
    dsimp only [witness]
    simp only [hex, ↓reduceDIte]
    exact hinj hex.choose_spec.symm
  have hcard : (Finset.univ.filter fun d_h => (ro.lookup (gSig d_h)).isSome).card ≤ ro.length :=
    ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
      ((List.toFinset_card_le _).trans (by simp))
  have hfilt := toOuterMeasure_filter_le (fun d_h => (ro.lookup (gSig d_h)).isSome) hcard
  simpa only [ZMod.card, gSig, ← hR] using hfilt

private theorem realUnifTail_nonHit_bad_eq {isElem : F.Desc × List Bool → Bool}
    (d : F.Desc) (width : ℕ) (pk : List Bool) (corrupt shares : List ℕ)
    (req : FROSTSignReq) (hnod : req.quorum.Nodup) (honestNonces : List (ℕ × ℕ × ℕ))
    (ro : List (List Bool × BitString width))
    (hnh : ∀ i ∈ req.quorum, (ro.lookup (F.frostBindPayload d pk i req.msg
      (F.frostSessionCommitsB d req.quorum corrupt req.corruptCommits
        honestNonces))).isSome = false) :
    (F.frostRealUnifTail isElem d width pk corrupt shares req honestNonces ro).toOuterMeasure
        {x | x.2 = true} =
      ∑' cs : List (BitString width), sampleBindVecs width req.quorum.length cs *
        if cs.length = req.quorum.length ∧ (ro.lookup (F.frostSigPayload d (F.frostGroupCommitWord
            isElem d (((F.frostSessionCommitsB d req.quorum corrupt req.corruptCommits
              honestNonces).map Prod.snd).zip ((cs.map List.ofFn).map ofBits))) pk req.msg)).isSome
        then 1 else 0 := by
  let commitsB := F.frostSessionCommitsB d req.quorum corrupt req.corruptCommits honestNonces
  let pts := req.quorum.map fun i => F.frostBindPayload d pk i req.msg commitsB
  have hpts_nod : pts.Nodup :=
    hnod.map fun i₁ i₂ h => (F.frostBindPayload_injective h).2.2.1
  have hpts_fr : ∀ w ∈ pts, ro.lookup w = none := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    cases hl : ro.lookup (F.frostBindPayload d pk i req.msg commitsB) with
    | none => rfl
    | some v =>
      have htrue := hnh i hi
      simp [commitsB, hl] at htrue
  dsimp only [frostRealUnifTail]
  have hmapM : ProbOracleComp.runWith (frostLazyROM width)
      (req.quorum.mapM fun i =>
        List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk i req.msg commitsB))
      ro = ProbOracleComp.runWith (frostLazyROM width)
      (pts.mapM fun w => List.take width <$> ProbOracleComp.query ((), w)) ro := by
    congr 1
    dsimp only [pts]
    induction req.quorum with
    | nil => rfl
    | cons i rest ih => simp only [List.map_cons, List.mapM_cons, ih]
  rw [hmapM, runWith_frostLazyROM_mapM_fresh width ro pts hpts_nod hpts_fr, PMF.bind_map,
    PMF.toOuterMeasure_bind_apply]
  have hlen_pts : pts.length = req.quorum.length := List.length_map _
  refine tsum_congr fun cs => ?_
  by_cases hcs : cs ∈ (sampleBindVecs width pts.length).support
  · have hlen : cs.length = req.quorum.length :=
      (sampleBindVecs_length width hcs).trans hlen_pts
    have hnot : F.frostSigPayload d (F.frostGroupCommitWord isElem d
        ((commitsB.map Prod.snd).zip ((cs.map List.ofFn).map ofBits))) pk req.msg ∉ pts := by
      intro hm
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
      exact F.frostBindPayload_ne_frostSigPayload d d _ _ _ i _ _ _ hi
    have hlu := lookup_reverse_zip_add ro _ pts cs hnot
    have hconst : ∀ {γ δ : Type} (μ : PMF γ) (f : γ → δ × Bool) (b : Bool),
        (∀ x, (f x).2 = b) → μ.toOuterMeasure (f ⁻¹' {x | x.2 = true}) = if b then 1 else 0 := by
      intro γ δ μ f b hfb
      cases b
      · have hs : f ⁻¹' {x | x.2 = true} = ∅ := by ext x; simp [hfb x]
        rw [hs, PMF.toOuterMeasure_apply]; simp
      · have hs : f ⁻¹' {x | x.2 = true} = Set.univ := by ext x; simp [hfb x]
        rw [hs, PMF.toOuterMeasure_apply]; simp [PMF.tsum_coe]
    let sigPt := F.frostSigPayload d (F.frostGroupCommitWord isElem d
      ((commitsB.map Prod.snd).zip ((cs.map List.ofFn).map ofBits))) pk req.msg
    dsimp only [Function.comp_apply]
    rw [PMF.toOuterMeasure_map_apply]
    refine congrArg₂ (· * ·) (by rw [hlen_pts]) ?_
    refine (hconst _ _ (ro.lookup sigPt).isSome fun _ => ?_).trans ?_
    · exact congrArg Option.isSome hlu
    · cases (ro.lookup sigPt).isSome <;> simp [hlen]
  · have h0 : sampleBindVecs width pts.length cs = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr hcs
    rw [← hlen_pts, h0]
    simp only [zero_mul]

private theorem tail_avg_tsum_split {α β : Type*} (μ₁ : PMF α) (μ₂ : PMF β)
    (hit : α → Prop) [DecidablePred hit]
    {P : α → β → Prop} [∀ a b, Decidable (P a b)] :
    ∑' a : α, ((if hit a then μ₁ a else 0) +
        μ₁ a * ∑' b : β, μ₂ b * if P a b then 1 else 0) =
      μ₁.toOuterMeasure {a | hit a} +
        ∑' b : β, μ₂ b * ∑' a : α, μ₁ a * if P a b then 1 else 0 := by
  rw [tsum_add, PMF.toOuterMeasure_apply]
  refine congrArg₂ (· + ·) (tsum_congr fun a => by simp [Set.indicator_apply]) ?_
  calc ∑' a : α, μ₁ a * ∑' b : β, μ₂ b * (if P a b then 1 else 0)
      = ∑' a : α, ∑' b : β, μ₁ a * (μ₂ b * if P a b then 1 else 0) :=
        tsum_congr fun a => ENNReal.tsum_mul_left.symm
    _ = ∑' b : β, ∑' a : α, μ₁ a * (μ₂ b * if P a b then 1 else 0) := tsum_comm
    _ = ∑' b : β, μ₂ b * ∑' a : α, μ₁ a * if P a b then 1 else 0 :=
        tsum_congr fun b => by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun a => by ring

private theorem realUnifSignStep_tail_avg_le {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (width : ℕ) (pk : List Bool) (corrupt shares : List ℕ)
    (req : FROSTSignReq) (hnod : req.quorum.Nodup)
    (hcor : F.frostCorruptCommitsValid isElem d corrupt req.quorum req.corruptCommits = true)
    (restN : List (ℕ × ℕ × ℕ)) {hIdx : ℕ} (hh : hIdx ∈ req.quorum)
    (hnc : corrupt.contains hIdx = false)
    (hrest : ∀ i ∈ req.quorum,
      corrupt.contains i = false → i ≠ hIdx → ∃ de, restN.lookup i = some de)
    (e_h : ZMod (F.order d)) (ro : List (List Bool × BitString width)) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun d_h =>
      F.frostRealUnifTail isElem d width pk corrupt shares req
        ((hIdx, d_h.val, e_h.val) :: restN) ro).toOuterMeasure {x | x.2 = true} ≤
      2 * (ro.length : ℝ≥0∞) / F.order d := by
  classical
  let f := fun d_h : ZMod (F.order d) =>
    F.frostSessionCommitsB d req.quorum corrupt req.corruptCommits
      ((hIdx, d_h.val, e_h.val) :: restN)
  let hitB : ZMod (F.order d) → Prop := fun d_h =>
    ∃ i ∈ req.quorum, (ro.lookup (F.frostBindPayload d pk i req.msg (f d_h))).isSome
  have hS := toOuterMeasure_filter_le hitB (by convert card_bindHit_le F hh hnc e_h pk req.msg ro)
  rw [ZMod.card] at hS
  rw [PMF.toOuterMeasure_bind_apply]
  let g := fun (d_h : ZMod (F.order d)) (cs : List (BitString width)) =>
    (ro.lookup (F.frostSigPayload d (F.frostGroupCommitWord isElem d
      (((f d_h).map Prod.snd).zip ((cs.map List.ofFn).map ofBits))) pk req.msg)).isSome
  have hle : ∀ d_h : ZMod (F.order d),
      PMF.uniformOfFintype (ZMod (F.order d)) d_h *
        (F.frostRealUnifTail isElem d width pk corrupt shares req
          ((hIdx, d_h.val, e_h.val) :: restN) ro).toOuterMeasure {x | x.2 = true} ≤
      (if hitB d_h then PMF.uniformOfFintype (ZMod (F.order d)) d_h else 0) +
        PMF.uniformOfFintype (ZMod (F.order d)) d_h *
          ∑' cs, sampleBindVecs width req.quorum.length cs *
            if cs.length = req.quorum.length ∧ g d_h cs then 1 else 0 := fun d_h => by
    by_cases hhit : hitB d_h
    · simp only [hhit, ↓reduceIte]
      have hle1 : (F.frostRealUnifTail isElem d width pk corrupt shares req
          ((hIdx, d_h.val, e_h.val) :: restN) ro).toOuterMeasure {x | x.2 = true} ≤ 1 := by
        rw [PMF.toOuterMeasure_apply]
        exact (tsum_le_tsum fun x => Set.indicator_le_self _ _ _).trans_eq (PMF.tsum_coe _)
      exact (mul_le_of_le_one_right zero_le hle1).trans le_self_add
    · have hnh : ∀ i ∈ req.quorum, (ro.lookup (F.frostBindPayload d pk i req.msg (f d_h))).isSome =
          false := fun i hi => Bool.eq_false_iff.mpr fun h => hhit ⟨i, hi, h⟩
      simp only [hhit, ↓reduceIte, zero_add]
      rw [realUnifTail_nonHit_bad_eq F d width pk corrupt shares req hnod _ ro hnh]
  calc ∑' d_h, PMF.uniformOfFintype (ZMod (F.order d)) d_h *
        (F.frostRealUnifTail isElem d width pk corrupt shares req
          ((hIdx, d_h.val, e_h.val) :: restN) ro).toOuterMeasure {x | x.2 = true}
      ≤ ∑' d_h, ((if hitB d_h then PMF.uniformOfFintype (ZMod (F.order d)) d_h else 0) +
          PMF.uniformOfFintype (ZMod (F.order d)) d_h *
            ∑' cs, sampleBindVecs width req.quorum.length cs *
              if cs.length = req.quorum.length ∧ g d_h cs then 1 else 0) :=
        tsum_le_tsum hle
    _ = (PMF.uniformOfFintype (ZMod (F.order d))).toOuterMeasure {d_h | hitB d_h} +
          ∑' cs, sampleBindVecs width req.quorum.length cs *
            ∑' d_h, PMF.uniformOfFintype (ZMod (F.order d)) d_h *
              if cs.length = req.quorum.length ∧ g d_h cs then 1 else 0 :=
        tail_avg_tsum_split (PMF.uniformOfFintype (ZMod (F.order d)))
          (sampleBindVecs width req.quorum.length) hitB
          (P := fun d_h cs => cs.length = req.quorum.length ∧ g d_h cs)
    _ ≤ (ro.length : ℝ≥0∞) / F.order d +
          ∑' cs, sampleBindVecs width req.quorum.length cs * ((ro.length : ℝ≥0∞) / F.order d) := by
        refine add_le_add hS (tsum_le_tsum fun cs => mul_le_mul_of_nonneg_left ?_ zero_le)
        by_cases hcs : cs.length = req.quorum.length
        · have hcol := sigCollision_outer_le F hmem d width pk req.msg req.quorum corrupt
            req.corruptCommits restN hnod hh hnc hcor hrest e_h cs hcs ro
          rw [PMF.toOuterMeasure_apply, tsum_fintype] at hcol
          rw [tsum_fintype]
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun d_h _ => ?_)) hcol
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, g, f, hcs, true_and, mul_ite, mul_one,
            mul_zero]
        · simp [hcs]
    _ = 2 * (ro.length : ℝ≥0∞) / F.order d := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, two_mul, ENNReal.add_div]

private theorem realUnifSignStep_bad_le {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (corrupt shares : List ℕ)
    (hv : frostCorruptValid parties threshold corrupt = true)
    (reqWord : List Bool) (ro : List (List Bool × BitString width)) :
    (F.frostRealUnifSignStep isElem d parties threshold width pk corrupt shares reqWord
      ro).toOuterMeasure {x | x.2 = true} ≤ 2 * (ro.length : ℝ≥0∞) / F.order d := by
  dsimp only [frostRealUnifSignStep]
  split_ifs with hvalid
  · obtain ⟨hqv, hcor⟩ := Bool.and_eq_true_iff.mp hvalid
    obtain ⟨hIdx, rest, hhon⟩ := exists_honest_head hqv hv
    have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    have hmem_hon : hIdx ∈ (decFROSTSignReq.decode reqWord).quorum.filter
        fun i => !corrupt.contains i := by
      rw [hhon]; exact List.mem_cons_self
    have hh : hIdx ∈ (decFROSTSignReq.decode reqWord).quorum := (List.mem_filter.mp hmem_hon).1
    have hnc : corrupt.contains hIdx = false := by simpa using (List.mem_filter.mp hmem_hon).2
    have hnod := ((frostQuorumValid_iff parties threshold _).mp hqv).1
    rw [hhon, sampleNoncesUnif_cons_comm]
    refine toOuterMeasure_bind_le_const _ _ _ _ fun restN hrestN => ?_
    refine toOuterMeasure_bind_le_const _ _ _ _ fun e_h _ => ?_
    have hrest : ∀ i ∈ (decFROSTSignReq.decode reqWord).quorum,
        corrupt.contains i = false → i ≠ hIdx → ∃ de, restN.lookup i = some de := by
      intro i hi hci hne
      have hnotc : i ∉ corrupt := by simpa [List.contains_iff_mem] using hci
      have him : i ∈ hIdx :: rest := by
        rw [← hhon]
        exact List.mem_filter.mpr ⟨hi, by simp [hnotc]⟩
      rcases List.mem_cons.mp him with rfl | hir
      · exact absurd rfl hne
      · exact sampleNoncesUnif_lookup (F.order d) hrestN i hir
    exact realUnifSignStep_tail_avg_le F hmem d width pk corrupt shares _ hnod hcor restN hh hnc
      hrest e_h ro
  · simp

private theorem frostLazyROM_step_length {width : ℕ} {w ans : List Bool}
    {ro ro' : List (List Bool × BitString width)}
    (h : (ans, ro') ∈ (frostLazyROM width ((), w) ro).support) :
    ro'.length ≤ ro.length + 1 := by
  unfold frostLazyROM at h
  dsimp only at h
  cases hl : ro.lookup w with
  | some c =>
    rw [hl] at h
    supp_cases h
    omega
  | none =>
    rw [hl] at h
    supp_cases h
    simp

private theorem runWith_frostLazyROM_mapM_length {width : ℕ} {α : Type}
    (qs : List α) (f : α → List Bool) {anws : List (List Bool)}
    {ro ro' : List (List Bool × BitString width)}
    (h : (anws, ro') ∈ (ProbOracleComp.runWith (frostLazyROM width)
      (qs.mapM fun i => List.take width <$> ProbOracleComp.query ((), f i)) ro).support) :
    ro'.length ≤ ro.length + qs.length := by
  induction qs generalizing anws ro with
  | nil =>
    simp only [List.mapM_nil, ProbOracleComp.runWith_pure] at h
    supp_cases h
    simp
  | cons q qs ih =>
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] at h
    supp_cases h
    rename_i p₁ h₁ p₂ ha₂
    rcases p₁ with ⟨c₁, ro₁'⟩
    rcases p₂ with ⟨a₂, ro₂⟩
    dsimp only [Prod.map, id_eq] at ha₂ ⊢
    have l₁ := frostLazyROM_step_length h₁
    have l₂ := ih (ro := ro₁') ha₂
    simp only [List.length_cons] at l₂ ⊢
    omega

private theorem realUnifSignStep_length_le {isElem : F.Desc × List Bool → Bool}
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (corrupt shares : List ℕ)
    (reqWord : List Bool) {ro ro' : List (List Bool × BitString width)}
    {ans : List Bool} {hit : Bool}
    (h : ((ans, ro'), hit) ∈ (F.frostRealUnifSignStep isElem d parties threshold width pk
      corrupt shares reqWord ro).support) :
    ro'.length ≤ ro.length + parties + 1 := by
  dsimp only [frostRealUnifSignStep] at h
  split_ifs at h with hv
  · have hq := (frostQuorumValid_iff parties threshold (decFROSTSignReq.decode reqWord).quorum).mp
      (Bool.and_eq_true_iff.mp hv).1
    supp_cases h [frostRealUnifTail]
    rename_i _ _ pBind hbind pSig hsig
    rcases pBind with ⟨rhoBits, roBind⟩
    rcases pSig with ⟨cBits, ro''⟩
    dsimp only at ⊢
    have l₁ : roBind.length ≤ ro.length + (decFROSTSignReq.decode reqWord).quorum.length :=
      runWith_frostLazyROM_mapM_length (decFROSTSignReq.decode reqWord).quorum
        (fun i => F.frostBindPayload d pk i (decFROSTSignReq.decode reqWord).msg _) hbind
    have l₂ : ro''.length ≤ roBind.length + 1 := frostLazyROM_step_length hsig
    have hql := hq.2.2.2
    omega
  · supp_cases h
    omega

private theorem frostRealUnifFlag_toOuterMeasure_bad_le
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool)
    (corrupt shares : List ℕ) (hv : frostCorruptValid parties threshold corrupt = true)
    {prog : WordOracleComp Bool (List Bool × List Bool)} {B : ℕ}
    (hB : prog.IsQueryBounded B) :
    (ProbOracleComp.runWith
      (F.frostRealUnifFlag isElem d parties threshold width pk corrupt shares) prog
      (([], []), false)).toOuterMeasure {x | x.2.2 = true} ≤
      (((2 * B ^ 2 * (parties + 1) : ℕ) : ℝ≥0∞) / F.order d) := by
  let St := (List (List Bool × BitString width) × List (List Bool)) × Bool
  let h₁ := F.frostRealUnifFlag isElem d parties threshold width pk corrupt shares
  let budget : St → ℝ≥0∞ := fun s => 2 * (s.1.1.length : ℝ≥0∞) / F.order d
  let δ : ℝ≥0∞ := 2 * (parties + 1 : ℝ≥0∞) / F.order d
  have hstep : ∀ q (s : St), ¬(s.2 = true) →
      (h₁ q s).toOuterMeasure {x | x.2.2 = true} ≤ (1 : ℕ) * budget s := by
    rintro ⟨b, w⟩ ⟨⟨ro, msgs⟩, flag⟩ hnf
    obtain rfl := Bool.eq_false_iff.mpr hnf
    cases b
    · simp only [Nat.cast_one, one_mul, h₁, frostRealUnifFlag, Bool.false_or,
        PMF.toOuterMeasure_map_apply]
      exact realUnifSignStep_bad_le F hmem d parties threshold width pk corrupt shares hv w ro
    · simp [h₁, frostRealUnifFlag, PMF.toOuterMeasure_map_apply]
  have hgrow : ∀ q (s : St), ¬(s.2 = true) → ∀ x ∈ (h₁ q s).support, ¬(x.2.2 = true) →
      budget x.2 ≤ budget s + δ := by
    rintro ⟨b, w⟩ ⟨⟨ro, msgs⟩, flag⟩ hnf ⟨a, ⟨⟨ro', msgs'⟩, flag'⟩⟩ hx hnf'
    obtain rfl := Bool.eq_false_iff.mpr hnf
    obtain rfl := Bool.eq_false_iff.mpr hnf'
    cases b
    · dsimp only [h₁, frostRealUnifFlag] at hx
      supp_cases hx
      rename_i step hsup _
      rcases step with ⟨⟨a₁, ro₁⟩, hit⟩
      have hlen := realUnifSignStep_length_le F d parties threshold width pk corrupt shares w hsup
      dsimp only [budget, δ]
      rw [← ENNReal.add_div]
      refine ENNReal.div_le_div_right ?_ _
      exact_mod_cast (show 2 * ro₁.length ≤ 2 * ro.length + 2 * (parties + 1) by omega)
    · dsimp only [h₁, frostRealUnifFlag] at hx
      supp_cases hx
      rename_i step hsup
      rcases step with ⟨a₁, ro₁⟩
      have hlen := frostLazyROM_step_length hsup
      dsimp only [budget, δ]
      rw [← ENNReal.add_div]
      refine ENNReal.div_le_div_right ?_ _
      exact_mod_cast (show 2 * ro₁.length ≤ 2 * ro.length + 2 * (parties + 1) by omega)
  have hbad := ProbOracleComp.toOuterMeasure_bad_le (fun _ => 1) budget δ hstep hgrow hB
    (hB.of_le fun _ => le_rfl) (s := (([], []), false))
    Bool.false_ne_true
  refine hbad.trans_eq ?_
  dsimp only [budget, δ]
  simp only [List.length_nil, Nat.cast_zero, mul_zero, div_eq_mul_inv]
  push_cast; ring

private theorem closeTo_realUnif_simUnif {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt shares : List ℕ) (hv : frostCorruptValid parties threshold corrupt = true)
    (hvks : ∀ i < parties,
      vks.getD i [] = F.encode d ((shares.getD i 0 : ZMod (F.order d)) • F.generator d))
    {prog : WordOracleComp Bool (List Bool × List Bool)} {B : ℕ}
    (hB : prog.IsQueryBounded B) :
    CloseTo
      (ProbOracleComp.runWith (F.frostRealUnifHandler isElem d parties threshold width pk
        corrupt shares) prog ([], []))
      (ProbOracleComp.runWith (F.frostSimUnifHandler isElem d parties threshold width pk vks
        corrupt) prog ([], []))
      (((2 * B ^ 2 * (parties + 1) : ℕ) : ℝ≥0∞) / F.order d) := by
  let St := (List (List Bool × BitString width) × List (List Bool)) × Bool
  let h₁ := F.frostRealUnifFlag isElem d parties threshold width pk corrupt shares
  let h₂ := F.frostSimUnifFlag isElem d parties threshold width pk vks corrupt
  have hagree : ∀ q (s : St), True → ¬(s.2 = true) → ∀ a (s' : St), ¬(s'.2 = true) →
      h₁ q s (a, s') = h₂ q s (a, s') := by
    rintro q ⟨⟨ro, msgs⟩, flag⟩ _ hnf a ⟨⟨ro', msgs'⟩, flag'⟩ hnf'
    obtain rfl := Bool.eq_false_iff.mpr hnf
    obtain rfl := Bool.eq_false_iff.mpr hnf'
    exact realUnifFlag_eq_simUnifFlag_of_good F isElem d parties threshold width pk vks corrupt
      shares hvks q ro msgs a ro' msgs'
  have habs : ∀ q (s : St), s.2 = true → ∀ x ∈ (h₁ q s).support, x.2.2 = true := by
    rintro ⟨b, w⟩ ⟨⟨ro, msgs⟩, flag⟩ hf ⟨a, ⟨⟨ro', msgs'⟩, flag'⟩⟩ hx
    subst hf
    cases b
    · dsimp only [h₁, frostRealUnifFlag] at hx
      supp_cases hx
      simp
    · dsimp only [h₁, frostRealUnifFlag] at hx
      supp_cases hx
      rfl
  have hclose := ProbOracleComp.closeTo_runWith_of_untilBad_inv h₁ h₂ (fun _ => True)
    (fun s => s.2 = true) (fun _ _ _ _ _ _ _ _ => trivial) habs hagree prog
    (s₀ := (([], []), false)) trivial Bool.false_ne_true
  have hproj : ∀ (flagH : Bool × List Bool → StateT St PMF (List Bool))
      (unifH : Bool × List Bool → StateT (List (List Bool × BitString width) × List (List Bool))
        PMF (List Bool)),
      (∀ q st b, (flagH q (st, b)).map (Prod.map id Prod.fst) = unifH q st) →
      (ProbOracleComp.runWith flagH prog (([], []), false)).map (Prod.map id Prod.fst) =
        ProbOracleComp.runWith unifH prog ([], []) := fun fH uH hs =>
    ProbOracleComp.runWith_map_fst fH uH hs prog ([], []) false
  have hcm := hclose.map (Prod.map id Prod.fst)
  rw [hproj h₁ (F.frostRealUnifHandler isElem d parties threshold width pk corrupt shares)
      (by rintro ⟨b, w⟩ ⟨ro, msgs⟩ flag; cases b <;>
        simp [h₁, frostRealUnifFlag, frostRealUnifHandler, PMF.map_comp, Function.comp_def]),
    hproj h₂ (F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt)
      (by rintro ⟨b, w⟩ ⟨ro, msgs⟩ flag; cases b <;>
        simp [h₂, frostSimUnifFlag, frostSimUnifHandler, PMF.map_comp, Function.comp_def])] at hcm
  exact hcm.mono (frostRealUnifFlag_toOuterMeasure_bad_le F hmem d parties threshold width pk
    corrupt shares hv hB)

/-- Statistical closeness from the real FROST signing/ROM oracle handler `frostGameHandler` to the
simulated handler `frostSimUnifHandler`, combining `sampleExp` replacement and the aggregate
commitment collision bound. -/
theorem closeTo_frostGameHandler_simUnif {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (n : ℕ) (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt shares : List ℕ) (hv : frostCorruptValid parties threshold corrupt = true)
    (hvks : ∀ i < parties,
      vks.getD i [] = F.encode d ((shares.getD i 0 : ZMod (F.order d)) • F.generator d))
    {prog : WordOracleComp Bool (List Bool × List Bool)} {B : ℕ}
    (hB : prog.IsQueryBounded B) :
    CloseTo
      (ProbOracleComp.runWith (F.frostGameHandler isElem n d parties threshold width pk
        corrupt shares) prog ([], []))
      (ProbOracleComp.runWith (F.frostSimUnifHandler isElem d parties threshold width pk vks
        corrupt) prog ([], []))
      ((B : ℝ≥0∞) * (((2 * parties : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) : ℝ≥0) +
        (((2 * B ^ 2 * (parties + 1) : ℕ) : ℝ≥0∞) / F.order d)) :=
  (F.closeTo_frostGameHandler_realUnif isElem n d parties threshold width pk corrupt shares
    hB).trans
    (F.closeTo_realUnif_simUnif hmem d parties threshold width pk vks corrupt shares hv hvks hB)

end Cslib.Crypto.PrimeOrderGroupFamily
