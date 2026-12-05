/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Crypto.Computational.FROST.Scheme
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.Negligible

/-!
# Computational EUF-CMA security of word-level FROST under discrete logarithm

This module formalizes computational EUF-CMA security in the random-oracle model for the
word-level FROST threshold Schnorr signature scheme
(`CslibFrontier/Crypto/Computational/FROST/Scheme.lean`, following Komlo and Goldberg, SAC 2020)
via a concrete two-pass forking reduction to `PrimeOrderGroupFamily.DiscreteLog`.

## Security model and explicit scope

* **Static corruption (`corrupt.length < threshold`):** A two-stage adversary `FROSTForger`
  first runs `chooseCorrupt n d` before key generation to output a duplicate-free list `corrupt` of
  party indices `< parties n` with `corrupt.length < threshold n` together with Stage-1 state
  `st1`, and then receives `FROSTForgeInput` `(pk, vks, corruptShares, st1)` in `forge`.
* **Session-scoped non-concurrent signing oracle (`frostSignSession`):** Stage 2 interacts with
  two external word channels: `false` invokes `frostSignSession` for a single full-round signing
  call `(quorum, msg, corruptCommits)` returning all honest `(i, (D_i, E_i), z_i)` replies, and
  `true` queries the shared `width n`-bit lazy random oracle (`frostLazyROM`). Interactive
  concurrent/parallel ROS sessions and distributed key generation are outside this model.
* **Reduction structure:** Assuming `PrimeOrderGroupFamily.DiscreteLog`, replacing `sampleExp`
  by exact uniform draws on `ZMod q` costs `(threshold + B * 2 * parties) / 2 ^ n`, Shamir
  polynomial equivocation (`padCorruptIndices` + `evalAtNodes`) decouples `sk` and `vks`, the
  simulation hop using `frostSimCommitPair` agrees identically outside an aggregate commitment
  collision `sigPt ∈ roCache` (`≤ 2 * B^2 * (parties + 1) / q`), and two-pass forking
  (`OracleComp.le_add_sqrt_fork`) extracts the discrete logarithm of `pk` via `extractNat`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.frostCorruptValid`: validates static corruption sets.
* `Cslib.Crypto.PrimeOrderGroupFamily.FROSTForger`: two-stage static-corruption ROM forger.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostGameHandler`,
  `Cslib.Crypto.PrimeOrderGroupFamily.frostEufCmaGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.FROSTSecure`: static-corruption EUF-CMA game and notion.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostDiscreteLogAdversary`: native two-pass forking
  discrete-logarithm adversary built from a `FROSTForger`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_frostDiscreteLogAdversary`: strict uniform PPT
  certificate for the discrete-logarithm reduction adversary.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.frost_eufCma`: FROST satisfies `FROSTSecure`
  under `PrimeOrderGroupFamily.DiscreteLog` (for any efficient group-membership tester `isElem`).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DiscreteLog.frost_eufCma`: specialization to a
  `DecodablePrimeOrderGroupFamily`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.FROST
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### 1. Public static-corruption EUF-CMA security notion -/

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
    let (quorum, msg, corruptCommits) := decFROSTSignReq.decode reqWord
    let valid := frostQuorumValid parties threshold quorum &&
      F.frostCorruptCommitsValid isElem d corrupt quorum corruptCommits
    let msgs' := if valid then msg :: msgs else msgs
    (ProbOracleComp.runWith (frostLazyROM width)
      (F.frostSignSession isElem n d parties threshold width pk corrupt shares reqWord) ro).map
      fun (ans, ro') => (ans, (ro', msgs'))
  | (true, w), (ro, msgs) =>
    (frostLazyROM width ((), w) ro).map fun (ans, ro') => (ans, (ro', msgs))

/-- Static-corruption EUF-CMA security game for word-level FROST against a single-round
session-scoped signing oracle and shared lazy random oracle. -/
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

/-- Static-corruption EUF-CMA security for word-level FROST: every efficient two-stage forger
succeeds in `frostEufCmaGame` with negligible probability. -/
@[expose] def FROSTSecure (isElem : F.Desc × List Bool → Bool) (description : ℕ → F.Desc)
    (parties threshold width : ℕ → ℕ) : Prop :=
  ∀ A : FROSTForger F, A.IsPPT →
    Negligible fun n => Game.succProbability (F.frostEufCmaGame isElem description parties
      threshold width A n)

/-! ### 2. Padding static corruptions and Shamir polynomial equivocation -/

private def padCorruptIndices (parties threshold : ℕ) (corrupt : List ℕ) : List ℕ :=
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

private theorem computableInPolyTime_padCorruptIndices {α : Type} {enc : α ↪ List Bool}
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
      (encProd enc encNat) encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains (hcorr.comp (by fun_prop)) (by fun_prop))
  have hfilt := ComputableInPolyTime.filterWithInput (test := fun a i => !(corrupt a).contains i)
    hrange hmem
  have hcnt : ComputableInPolyTime (fun a => threshold a - 1 - (corrupt a).length)
      enc encUnary := by
    have hlen : ComputableInPolyTime (fun a => (corrupt a).length) enc encUnary :=
      (ComputableInPolyTime.length encNat).comp hcorr
    exact ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' ht (ComputableInPolyTime.const 1)) hlen
  have htake := (ComputableInPolyTime.takeUnary encNat).comp (hfilt.prod hcnt)
  exact (ComputableInPolyTime.listAppend encNat).comp (hcorr.prod htake)

private noncomputable def polyOfFin {q k : ℕ} (c : Fin k → ZMod q) : Polynomial (ZMod q) :=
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

private noncomputable def frostKeyTupleOfPoly (d : F.Desc) (parties : ℕ)
    (f : Polynomial (ZMod (F.order d))) : List Bool × List (List Bool) × List ℕ :=
  let pk := F.encode d (f.eval 0 • F.generator d)
  let shares := (List.range parties).map fun i : ℕ => (f.eval ((i : ZMod (F.order d)) + 1)).val
  let vks := shares.map fun (s : ℕ) => F.encode d ((s : ZMod (F.order d)) • F.generator d)
  (pk, vks, shares)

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

private theorem closeTo_frostKeyGen_uniform (n : ℕ) (d : F.Desc) (parties threshold : ℕ)
    (ht : 1 ≤ threshold) :
    CloseTo (ProbComp.eval (F.frostKeyGen n d parties threshold))
      ((PMF.uniformOfFintype (Fin threshold → ZMod (F.order d))).map fun c =>
        F.frostKeyTupleOfPoly d parties (polyOfFin c)) (threshold / 2 ^ n : ℝ≥0) := by
  refine Game.closeTo_iff_forall_advantage_bind_le.mpr fun test => ?_
  simp only [frostKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_iid,
    PMF.bind_map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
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

private theorem uniformOfFintype_fin_succ (α : Type*) [Fintype α] [Nonempty α] (m : ℕ) :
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

private noncomputable def evalAtNodesEquiv (d : F.Desc) {parties threshold : ℕ}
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

private def equivocatedVec {α : Type*} {t : ℕ} (ht : 1 ≤ t)
    (x : α) (xs : Fin (t - 1) → α) : Fin t → α :=
  (Fin.cons x xs) ∘ (finCongr (Nat.sub_add_cancel ht)).symm

private theorem equivocated_frostKeyGen (d : F.Desc) {parties threshold : ℕ}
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

private theorem equivocated_vks_and_corruptShares (d : F.Desc) {parties threshold : ℕ}
    (ht : 1 ≤ threshold) (htp : threshold ≤ parties) (hpq : parties < F.order d)
    {corrupt : List ℕ} (hv : frostCorruptValid parties threshold corrupt = true)
    (sk : ZMod (F.order d)) (augShares : Fin (threshold - 1) → ZMod (F.order d)) :
    let augSet := padCorruptIndices parties threshold corrupt
    let e := F.evalAtNodesEquiv d ht htp hpq hv
    let f := polyOfFin (e.symm (equivocatedVec ht sk augShares))
    let tup := F.frostKeyTupleOfPoly d parties f
    tup.1 = F.encode d (sk • F.generator d) ∧
    tup.2.1 = (List.range parties).map (fun i =>
      F.frostInterpVK d (F.encode d (sk • F.generator d)) augSet
        (List.ofFn fun k => (augShares k).val) i) ∧
    corrupt.map (fun i => (i, tup.2.2.getD i 0)) =
      corrupt.zip ((List.ofFn fun k => (augShares k).val).take corrupt.length) ∧
    ∀ i < parties, ((tup.2.2.getD i 0 : ZMod (F.order d)) • F.generator d) =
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
  dsimp only [frostKeyTupleOfPoly]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, ZMod.natCast_zmod_val]

/-! ### 3. Simulator, `sampleExp` replacement, and aggregate-commitment collision bound -/

private theorem closeTo_sampleExp_zmod (n : ℕ) (d : F.Desc) :
    CloseTo ((ProbComp.eval (F.sampleExp n d)).map fun k : ℕ => (k : ZMod (F.order d)))
      (PMF.uniformOfFintype (ZMod (F.order d))) (1 / 2 ^ n : ℝ≥0) :=
  (F.closeTo_uniform_sampleExp n d).symm

private noncomputable def sampleNoncesUnif (q : ℕ) [NeZero q] :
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
    simp only [sampleNoncesUnif, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      List.map_cons, ZMod.natCast_zmod_val]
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
  simp only [sampleNoncesUnif, PMF.bind_bind, PMF.bind_map, Function.comp_def]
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

private def frostSimCommitsB (d : F.Desc) (quorum corrupt : List ℕ)
    (vks : List (List Bool)) (corruptCommits : List (ℕ × FROSTCommitWord))
    (simNonces : List (ℕ × ℕ × ℕ)) (cNat : ℕ) : List (ℕ × FROSTCommitWord) :=
  quorum.map fun i =>
    if corrupt.contains i then (i, frostLookupCommit corruptCommits i)
    else (simNonces.lookup i).elim (i, ([], [])) fun ue =>
      (i, F.frostSimCommitPair d (vks.getD i []) ue.1 ue.2
        (frostLagrangeWeight (F.order d) quorum i) cNat)

private def frostSimReplies (d : F.Desc) (corrupt : List ℕ)
    (commitsB : List (ℕ × FROSTCommitWord)) (simNonces : List (ℕ × ℕ × ℕ))
    (rhoNats : List ℕ) : List FROSTShareReply :=
  ((commitsB.zip rhoNats).filter fun p => !corrupt.contains p.1.1).map fun ((i, cp), rho) =>
    (simNonces.lookup i).elim (i, cp, []) fun ue =>
      (i, cp, ((ue.1 + ue.2 * rho) % F.order d).bits)

private noncomputable def frostRealUnifTail (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (width : ℕ) (pk : List Bool) (corrupt shares : List ℕ)
    (req : FROSTSignReq) (honestNonces : List (ℕ × ℕ × ℕ))
    (ro : List (List Bool × BitString width)) :
    PMF ((List Bool × List (List Bool × BitString width)) × Bool) :=
  let commitsB := F.frostSessionCommitsB d req.1 corrupt req.2.2 honestNonces
  (ProbOracleComp.runWith (frostLazyROM width) (req.1.mapM fun i =>
    List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk i req.2.1 commitsB))
    ro).bind fun (rhoBits, roBind) =>
  let rhoNats := rhoBits.map ofBits
  let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
  let sigPt := F.frostSigPayload d R pk req.2.1
  let hit := (roBind.lookup sigPt).isSome
  (frostLazyROM width ((), sigPt) roBind).map fun (cBits, ro') =>
    let replies := F.frostSessionReplies d req.1 corrupt shares commitsB honestNonces
      rhoNats (ofBits (cBits.take width))
    ((encSilentOption (encList encFROSTShareReply) (some replies), ro'), hit)

private noncomputable def frostRealUnifSignStep (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool)
    (corrupt shares : List ℕ) (reqWord : List Bool)
    (ro : List (List Bool × BitString width)) :
    PMF ((List Bool × List (List Bool × BitString width)) × Bool) :=
  let req := decFROSTSignReq.decode reqWord
  if frostQuorumValid parties threshold req.1 &&
      F.frostCorruptCommitsValid isElem d corrupt req.1 req.2.2 then
    haveI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    let honest := req.1.filter fun i => !corrupt.contains i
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
    let valid := frostQuorumValid parties threshold req.1 &&
      F.frostCorruptCommitsValid isElem d corrupt req.1 req.2.2
    let msgs' := if valid then req.2.1 :: msgs else msgs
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
    let valid := frostQuorumValid parties threshold req.1 &&
      F.frostCorruptCommitsValid isElem d corrupt req.1 req.2.2
    let msgs' := if valid then req.2.1 :: msgs else msgs
    (F.frostRealUnifSignStep isElem d parties threshold width pk corrupt shares reqWord ro).map
      fun ((ans, ro'), hit) => (ans, ((ro', msgs'), flag || hit))
  | (true, w), ((ro, msgs), flag) =>
    (frostLazyROM width ((), w) ro).map fun (ans, ro') => (ans, ((ro', msgs), flag))

private noncomputable def frostSimUnifTail (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) (req : FROSTSignReq) (cSim : BitString width)
    (simNonces : List (ℕ × ℕ × ℕ)) (ro : List (List Bool × BitString width)) :
    PMF ((List Bool × List (List Bool × BitString width)) × Bool) :=
  let commitsB := F.frostSimCommitsB d req.1 corrupt vks req.2.2 simNonces
    (ofBits (List.ofFn cSim))
  (ProbOracleComp.runWith (frostLazyROM width) (req.1.mapM fun i =>
    List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk i req.2.1 commitsB))
    ro).map fun (rhoBits, roBind) =>
  let rhoNats := rhoBits.map ofBits
  let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
  let sigPt := F.frostSigPayload d R pk req.2.1
  let hit := (roBind.lookup sigPt).isSome
  let ro' := if hit then roBind else (sigPt, cSim) :: roBind
  let replies := F.frostSimReplies d corrupt commitsB simNonces rhoNats
  ((encSilentOption (encList encFROSTShareReply) (some replies), ro'), hit)

private noncomputable def frostSimUnifSignStep (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) (reqWord : List Bool)
    (ro : List (List Bool × BitString width)) :
    PMF ((List Bool × List (List Bool × BitString width)) × Bool) :=
  let req := decFROSTSignReq.decode reqWord
  if frostQuorumValid parties threshold req.1 &&
      F.frostCorruptCommitsValid isElem d corrupt req.1 req.2.2 then
    haveI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    let honest := req.1.filter fun i => !corrupt.contains i
    (PMF.uniformOfFintype (BitString width)).bind fun cSim =>
      (sampleNoncesUnif (F.order d) honest).bind fun simNonces =>
        F.frostSimUnifTail isElem d width pk vks corrupt req cSim simNonces ro
  else
    PMF.pure ((encSilentOption (encList encFROSTShareReply) none, ro), false)

private noncomputable def frostSimUnifHandler (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) :
    Bool × List Bool →
      StateT (List (List Bool × BitString width) × List (List Bool)) PMF (List Bool)
  | (false, reqWord), (ro, msgs) =>
    let req := decFROSTSignReq.decode reqWord
    let valid := frostQuorumValid parties threshold req.1 &&
      F.frostCorruptCommitsValid isElem d corrupt req.1 req.2.2
    let msgs' := if valid then req.2.1 :: msgs else msgs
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
    let valid := frostQuorumValid parties threshold req.1 &&
      F.frostCorruptCommitsValid isElem d corrupt req.1 req.2.2
    let msgs' := if valid then req.2.1 :: msgs else msgs
    (F.frostSimUnifSignStep isElem d parties threshold width pk vks corrupt reqWord ro).map
      fun ((ans, ro'), hit) => (ans, ((ro', msgs'), flag || hit))
  | (true, w), ((ro, msgs), flag) =>
    (frostLazyROM width ((), w) ro).map fun (ans, ro') => (ans, ((ro', msgs), flag))

private theorem frostSignSession_runWith_tail (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (width : ℕ) (pk : List Bool)
    (corrupt shares : List ℕ) (req : FROSTSignReq) (honestNonces : List (ℕ × ℕ × ℕ))
    (ro : List (List Bool × BitString width)) :
    ProbOracleComp.runWith (frostLazyROM width) (do
      let commitsB := F.frostSessionCommitsB d req.1 corrupt req.2.2 honestNonces
      let rhoBits ← req.1.mapM fun i =>
        List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk i req.2.1 commitsB)
      let rhoNats := rhoBits.map ofBits
      let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
      let cBits ← List.take width <$> ProbOracleComp.query ((), F.frostSigPayload d R pk req.2.1)
      let replies := F.frostSessionReplies d req.1 corrupt shares commitsB honestNonces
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
    · have hq := (frostQuorumValid_iff parties threshold (decFROSTSignReq.decode reqWord).1).mp
        (Bool.and_eq_true_iff.mp hv).1
      have hlen : ((decFROSTSignReq.decode reqWord).1.filter fun i =>
          !corrupt.contains i).length ≤ parties :=
        (List.length_filter_le _ _).trans hq.2.2.2
      have hc := closeTo_sampleNonces_unif F n d
        ((decFROSTSignReq.decode reqWord).1.filter fun i => !corrupt.contains i)
      have hc' := hc.mono (show (((((2 * ((decFROSTSignReq.decode reqWord).1.filter fun i =>
          !corrupt.contains i).length : ℕ) : ℝ≥0) / 2 ^ n) : ℝ≥0) : ℝ≥0∞) ≤
          ((((2 * parties : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) by
        exact_mod_cast div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.mul_le_mul_left 2 hlen) (by positivity))
      rw [ProbOracleComp.runWith_sample_bind]
      have hrhs : PMF.map (fun x => (x.1, x.2, (decFROSTSignReq.decode reqWord).2.1 :: msgs))
          (PMF.map Prod.fst ((sampleNoncesUnif (F.order d)
            ((decFROSTSignReq.decode reqWord).1.filter fun i => !corrupt.contains i)).bind
            fun honestNonces =>
              F.frostRealUnifTail isElem d width pk corrupt shares
                (decFROSTSignReq.decode reqWord) honestNonces ro)) =
          PMF.map (fun x => (x.1, x.2, (decFROSTSignReq.decode reqWord).2.1 :: msgs))
            ((sampleNoncesUnif (F.order d)
              ((decFROSTSignReq.decode reqWord).1.filter fun i => !corrupt.contains i)).bind
              fun honestNonces =>
              ProbOracleComp.runWith (frostLazyROM width) (do
                let commitsB := F.frostSessionCommitsB d (decFROSTSignReq.decode reqWord).1 corrupt
                  (decFROSTSignReq.decode reqWord).2.2 honestNonces
                let rhoBits ← (decFROSTSignReq.decode reqWord).1.mapM fun i =>
                  List.take width <$> ProbOracleComp.query
                    ((), F.frostBindPayload d pk i (decFROSTSignReq.decode reqWord).2.1 commitsB)
                let rhoNats := rhoBits.map ofBits
                let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
                let cBits ← List.take width <$> ProbOracleComp.query
                  ((), F.frostSigPayload d R pk (decFROSTSignReq.decode reqWord).2.1)
                let replies := F.frostSessionReplies d (decFROSTSignReq.decode reqWord).1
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
  ext <;> simp only [ZMod.natCast_zmod_val]
  rw [zero_smul, sub_zero, add_smul, mul_smul, add_sub_cancel_right]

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
    congr 3
    rw [← ZMod.val_natCast (n := F.order d) (_ + de.2 * rho),
      ← ZMod.val_natCast (n := F.order d) (de.1 + de.2 * rho + _)]
    congr 1
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    ring

private theorem simUnifSignStep_comm_eq (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (hnz : NeZero (F.order d))
    (parties : ℕ) (pk : List Bool) (vks : List (List Bool)) (corrupt shares : List ℕ)
    (req : FROSTSignReq) (hq : ∀ i ∈ req.1, i < parties)
    (hvks : ∀ i < parties,
      vks.getD i [] = F.encode d ((shares.getD i 0 : ZMod (F.order d)) • F.generator d))
    (width : ℕ) (ro : List (List Bool × BitString width)) :
    ((PMF.uniformOfFintype (BitString width)).bind fun cSim =>
      (sampleNoncesUnif (F.order d) (req.1.filter fun i => !corrupt.contains i)).bind
        fun simNonces =>
      F.frostSimUnifTail isElem d width pk vks corrupt req cSim simNonces ro) =
      (sampleNoncesUnif (F.order d) (req.1.filter fun i => !corrupt.contains i)).bind
        fun honestNonces =>
      (ProbOracleComp.runWith (frostLazyROM width) (req.1.mapM fun i =>
        List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk i req.2.1
          (F.frostSessionCommitsB d req.1 corrupt req.2.2 honestNonces))) ro).bind
        fun (rhoBits, roBind) =>
      (PMF.uniformOfFintype (BitString width)).map fun cSim =>
        let commitsB := F.frostSessionCommitsB d req.1 corrupt req.2.2 honestNonces
        let rhoNats := rhoBits.map ofBits
        let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
        let sigPt := F.frostSigPayload d R pk req.2.1
        let hit := (roBind.lookup sigPt).isSome
        let ro'' := if hit then roBind else (sigPt, cSim) :: roBind
        let replies := F.frostSessionReplies d req.1 corrupt shares
          commitsB honestNonces rhoNats (ofBits (List.ofFn cSim))
        ((encSilentOption (encList encFROSTShareReply) (some replies), ro''), hit) := by
  conv_lhs =>
    arg 2; ext cSim
    rw [← sampleNoncesUnif_shift (fun i =>
      (ofBits (List.ofFn cSim) : ZMod (F.order d)) *
        (frostLagrangeWeight (F.order d) req.1 i : ZMod (F.order d)) *
        (shares.getD i 0 : ZMod (F.order d)))]
  have hbody : ∀ cSim : BitString width, ∀ honestNonces : List (ℕ × ℕ × ℕ),
      F.frostSimUnifTail isElem d width pk vks corrupt req cSim
        (honestNonces.map fun p => (p.1, ((p.2.1 : ZMod (F.order d)) +
          (ofBits (List.ofFn cSim) : ZMod (F.order d)) *
            (frostLagrangeWeight (F.order d) req.1 p.1 : ZMod (F.order d)) *
            (shares.getD p.1 0 : ZMod (F.order d))).val, p.2.2)) ro =
      (ProbOracleComp.runWith (frostLazyROM width) (req.1.mapM fun i =>
        List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk i req.2.1
          (F.frostSessionCommitsB d req.1 corrupt req.2.2 honestNonces))) ro).map
        fun (rhoBits, roBind) =>
        let commitsB := F.frostSessionCommitsB d req.1 corrupt req.2.2 honestNonces
        let rhoNats := rhoBits.map ofBits
        let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
        let sigPt := F.frostSigPayload d R pk req.2.1
        let hit := (roBind.lookup sigPt).isSome
        let ro'' := if hit then roBind else (sigPt, cSim) :: roBind
        let replies := F.frostSessionReplies d req.1 corrupt shares commitsB honestNonces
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
  · have hq := (frostQuorumValid_iff parties threshold (decFROSTSignReq.decode reqWord).1).mp
      (Bool.and_eq_true_iff.mp hv).1
    rw [simUnifSignStep_comm_eq F isElem d hnz parties pk vks corrupt shares _ hq.2.1 hvks]
    simp only [frostRealUnifTail, PMF.bind_apply]
    refine tsum_congr fun honestNonces => congrArg (_ * ·) (tsum_congr fun (rhoBits, roBind) => ?_)
    refine congrArg (_ * ·) ?_
    set sigPt := F.frostSigPayload d (F.frostGroupCommitWord isElem d
      (((F.frostSessionCommitsB d (decFROSTSignReq.decode reqWord).1 corrupt
        (decFROSTSignReq.decode reqWord).2.2 honestNonces).map Prod.snd).zip
        (rhoBits.map ofBits))) pk (decFROSTSignReq.decode reqWord).2.1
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
  have hget := congrArg (fun l => l.getD pos (0, ([], []))) heq
  simp only [frostSessionCommitsB, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hpos, Option.map_some, Option.getD_some, hquor, hnc,
    Bool.false_eq_true, ↓reduceIte, List.lookup_cons, beq_self_eq_true, Option.elim_some,
    Prod.mk.injEq, F.frostCommitPair_encode, ZMod.natCast_zmod_val] at hget
  have hD : (commitNonces (F.generator d) ⟨d₁, e_h⟩).D =
      (commitNonces (F.generator d) ⟨d₂, e_h⟩).D := (F.encode_injective d) hget.2.1
  exact F.smul_generator_injective d hD

private theorem sampleNoncesUnif_lookup (q : ℕ) [NeZero q] :
    ∀ {l : List ℕ} {nonces : List (ℕ × ℕ × ℕ)},
      nonces ∈ (sampleNoncesUnif q l).support → ∀ i ∈ l, ∃ de, nonces.lookup i = some de
  | [], _, _, i, hi => by simp at hi
  | a :: rest, _, hmem, i, hi => by
    simp only [sampleNoncesUnif, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨dZ, _, eZ, _, xs, hxs, rfl⟩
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
    simp only [sampleBindVecs, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    rcases h with ⟨c, _, rest, hrest, rfl⟩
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
       else (restN.lookup i).elim ([], []) fun de => F.frostCommitPair d de.1 de.2) =
        (F.encode d cp.D, F.encode d cp.E) := by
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
        fun q => ((F.encode d q.1.D, F.encode d q.1.E), q.2) := by
    have hmap : ((quorum.zip rhoNats).map fun p => (item p.1, p.2)).map
          (fun q => ((F.encode d q.1.D, F.encode d q.1.E), q.2)) =
        (quorum.map fun i => (F.encode d (item i).D, F.encode d (item i).E)).zip rhoNats := by
      rw [List.map_map, List.zip_map_left]; rfl
    rw [hmap]; unfold frostSessionCommitsB; rw [List.map_map]; congr 1
    refine List.map_congr_left fun i hi => ?_
    dsimp only [Function.comp_apply, item]
    by_cases hc : corrupt.contains i
    · have hne : i ≠ hIdx := fun h => by subst h; rw [hc] at hnc; cases hnc
      have hcpi : cp₀ i = (hpair i hi hne).choose := by
        dsimp only [cp₀]; split_ifs with h
        · rfl
        · exact absurd ⟨hi, hne⟩ h
      have h1 : (if corrupt.contains i then (i, frostLookupCommit cc i) else
          (((hIdx, d_h.val, e_h.val) :: restN).lookup i).elim (i, [], [])
            fun de => (i, F.frostCommitPair d de.1 de.2)) = (i, frostLookupCommit cc i) := by
        simp only [hc, ↓reduceIte]
      rw [h1, ite_eq_right fun h => absurd h hne, hcpi, ← (hpair i hi hne).choose_spec]
      simp only [hc, ↓reduceIte]
    · by_cases hih : i = hIdx
      · subst hih
        simp only [hnc, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, beq_self_eq_true,
          Option.elim_some, F.frostCommitPair_encode, commitNonces, ZMod.natCast_zmod_val]
      · have hcf : corrupt.contains i = false := Bool.eq_false_iff.mpr hc
        have hne_b : (i == hIdx) = false := beq_eq_false_iff_ne.mpr hih
        have hcpi : cp₀ i = (hpair i hi hih).choose := by
          dsimp only [cp₀]; split_ifs with h
          · rfl
          · exact absurd ⟨hi, hih⟩ h
        have h1 : (if corrupt.contains i then (i, frostLookupCommit cc i) else
            (((hIdx, d_h.val, e_h.val) :: restN).lookup i).elim (i, [], [])
              fun de => (i, F.frostCommitPair d de.1 de.2)) =
            (i, (restN.lookup i).elim ([], []) fun de => F.frostCommitPair d de.1 de.2) := by
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, hne_b]
          cases restN.lookup i <;> rfl
        rw [h1, ite_eq_right fun h => absurd h hih, hcpi, ← (hpair i hi hih).choose_spec]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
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
    (req : FROSTSignReq) (hnod : req.1.Nodup) (honestNonces : List (ℕ × ℕ × ℕ))
    (ro : List (List Bool × BitString width))
    (hnh : ∀ i ∈ req.1, (ro.lookup (F.frostBindPayload d pk i req.2.1
      (F.frostSessionCommitsB d req.1 corrupt req.2.2 honestNonces))).isSome = false) :
    (F.frostRealUnifTail isElem d width pk corrupt shares req honestNonces ro).toOuterMeasure
        {x | x.2 = true} =
      ∑' cs : List (BitString width), sampleBindVecs width req.1.length cs *
        if cs.length = req.1.length ∧ (ro.lookup (F.frostSigPayload d (F.frostGroupCommitWord
            isElem d (((F.frostSessionCommitsB d req.1 corrupt req.2.2 honestNonces).map
              Prod.snd).zip ((cs.map List.ofFn).map ofBits))) pk req.2.1)).isSome
        then 1 else 0 := by
  let commitsB := F.frostSessionCommitsB d req.1 corrupt req.2.2 honestNonces
  let pts := req.1.map fun i => F.frostBindPayload d pk i req.2.1 commitsB
  have hpts_nod : pts.Nodup :=
    hnod.map fun i₁ i₂ h => (F.frostBindPayload_injective h).2.2.1
  have hpts_fr : ∀ w ∈ pts, ro.lookup w = none := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    cases hl : ro.lookup (F.frostBindPayload d pk i req.2.1 commitsB) with
    | none => rfl
    | some v =>
      have htrue := hnh i hi
      simp [commitsB, hl] at htrue
  dsimp only [frostRealUnifTail]
  have hmapM : ProbOracleComp.runWith (frostLazyROM width)
      (req.1.mapM fun i =>
        List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk i req.2.1 commitsB))
      ro = ProbOracleComp.runWith (frostLazyROM width)
      (pts.mapM fun w => List.take width <$> ProbOracleComp.query ((), w)) ro := by
    congr 1
    dsimp only [pts]
    induction req.1 with
    | nil => rfl
    | cons i rest ih => simp only [List.map_cons, List.mapM_cons, ih]
  rw [hmapM, runWith_frostLazyROM_mapM_fresh width ro pts hpts_nod hpts_fr, PMF.bind_map,
    PMF.toOuterMeasure_bind_apply]
  have hlen_pts : pts.length = req.1.length := List.length_map _
  refine tsum_congr fun cs => ?_
  by_cases hcs : cs ∈ (sampleBindVecs width pts.length).support
  · have hlen : cs.length = req.1.length :=
      (sampleBindVecs_length width hcs).trans hlen_pts
    have hnot : F.frostSigPayload d (F.frostGroupCommitWord isElem d
        ((commitsB.map Prod.snd).zip ((cs.map List.ofFn).map ofBits))) pk req.2.1 ∉ pts := by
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
      ((commitsB.map Prod.snd).zip ((cs.map List.ofFn).map ofBits))) pk req.2.1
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
    (req : FROSTSignReq) (hnod : req.1.Nodup)
    (hcor : F.frostCorruptCommitsValid isElem d corrupt req.1 req.2.2 = true)
    (restN : List (ℕ × ℕ × ℕ)) {hIdx : ℕ} (hh : hIdx ∈ req.1)
    (hnc : corrupt.contains hIdx = false)
    (hrest : ∀ i ∈ req.1, corrupt.contains i = false → i ≠ hIdx → ∃ de, restN.lookup i = some de)
    (e_h : ZMod (F.order d)) (ro : List (List Bool × BitString width)) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun d_h =>
      F.frostRealUnifTail isElem d width pk corrupt shares req
        ((hIdx, d_h.val, e_h.val) :: restN) ro).toOuterMeasure {x | x.2 = true} ≤
      2 * (ro.length : ℝ≥0∞) / F.order d := by
  classical
  let f := fun d_h : ZMod (F.order d) =>
    F.frostSessionCommitsB d req.1 corrupt req.2.2 ((hIdx, d_h.val, e_h.val) :: restN)
  let hitB : ZMod (F.order d) → Prop := fun d_h =>
    ∃ i ∈ req.1, (ro.lookup (F.frostBindPayload d pk i req.2.1 (f d_h))).isSome
  have hS := toOuterMeasure_filter_le hitB (by convert card_bindHit_le F hh hnc e_h pk req.2.1 ro)
  rw [ZMod.card] at hS
  rw [PMF.toOuterMeasure_bind_apply]
  let g := fun (d_h : ZMod (F.order d)) (cs : List (BitString width)) =>
    (ro.lookup (F.frostSigPayload d (F.frostGroupCommitWord isElem d
      (((f d_h).map Prod.snd).zip ((cs.map List.ofFn).map ofBits))) pk req.2.1)).isSome
  have hle : ∀ d_h : ZMod (F.order d),
      PMF.uniformOfFintype (ZMod (F.order d)) d_h *
        (F.frostRealUnifTail isElem d width pk corrupt shares req
          ((hIdx, d_h.val, e_h.val) :: restN) ro).toOuterMeasure {x | x.2 = true} ≤
      (if hitB d_h then PMF.uniformOfFintype (ZMod (F.order d)) d_h else 0) +
        PMF.uniformOfFintype (ZMod (F.order d)) d_h *
          ∑' cs, sampleBindVecs width req.1.length cs *
            if cs.length = req.1.length ∧ g d_h cs then 1 else 0 := fun d_h => by
    by_cases hhit : hitB d_h
    · simp only [hhit, ↓reduceIte]
      have hle1 : (F.frostRealUnifTail isElem d width pk corrupt shares req
          ((hIdx, d_h.val, e_h.val) :: restN) ro).toOuterMeasure {x | x.2 = true} ≤ 1 := by
        rw [PMF.toOuterMeasure_apply]
        exact (tsum_le_tsum fun x => Set.indicator_le_self _ _ _).trans_eq (PMF.tsum_coe _)
      exact (mul_le_of_le_one_right zero_le hle1).trans le_self_add
    · have hnh : ∀ i ∈ req.1, (ro.lookup (F.frostBindPayload d pk i req.2.1 (f d_h))).isSome =
          false := fun i hi => Bool.eq_false_iff.mpr fun h => hhit ⟨i, hi, h⟩
      simp only [hhit, ↓reduceIte, zero_add]
      rw [realUnifTail_nonHit_bad_eq F d width pk corrupt shares req hnod _ ro hnh]
  calc ∑' d_h, PMF.uniformOfFintype (ZMod (F.order d)) d_h *
        (F.frostRealUnifTail isElem d width pk corrupt shares req
          ((hIdx, d_h.val, e_h.val) :: restN) ro).toOuterMeasure {x | x.2 = true}
      ≤ ∑' d_h, ((if hitB d_h then PMF.uniformOfFintype (ZMod (F.order d)) d_h else 0) +
          PMF.uniformOfFintype (ZMod (F.order d)) d_h *
            ∑' cs, sampleBindVecs width req.1.length cs *
              if cs.length = req.1.length ∧ g d_h cs then 1 else 0) :=
        tsum_le_tsum hle
    _ = (PMF.uniformOfFintype (ZMod (F.order d))).toOuterMeasure {d_h | hitB d_h} +
          ∑' cs, sampleBindVecs width req.1.length cs *
            ∑' d_h, PMF.uniformOfFintype (ZMod (F.order d)) d_h *
              if cs.length = req.1.length ∧ g d_h cs then 1 else 0 :=
        tail_avg_tsum_split (PMF.uniformOfFintype (ZMod (F.order d)))
          (sampleBindVecs width req.1.length) hitB
          (P := fun d_h cs => cs.length = req.1.length ∧ g d_h cs)
    _ ≤ (ro.length : ℝ≥0∞) / F.order d +
          ∑' cs, sampleBindVecs width req.1.length cs * ((ro.length : ℝ≥0∞) / F.order d) := by
        refine add_le_add hS (tsum_le_tsum fun cs => mul_le_mul_of_nonneg_left ?_ zero_le)
        by_cases hcs : cs.length = req.1.length
        · have hcol := sigCollision_outer_le F hmem d width pk req.2.1 req.1 corrupt req.2.2
            restN hnod hh hnc hcor hrest e_h cs hcs ro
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
    have hmem_hon : hIdx ∈ (decFROSTSignReq.decode reqWord).1.filter
        fun i => !corrupt.contains i := by
      rw [hhon]; exact List.mem_cons_self
    have hh : hIdx ∈ (decFROSTSignReq.decode reqWord).1 := (List.mem_filter.mp hmem_hon).1
    have hnc : corrupt.contains hIdx = false := by simpa using (List.mem_filter.mp hmem_hon).2
    have hnod := ((frostQuorumValid_iff parties threshold _).mp hqv).1
    rw [hhon, sampleNoncesUnif_cons_comm]
    refine toOuterMeasure_bind_le_const _ _ _ _ fun restN hrestN => ?_
    refine toOuterMeasure_bind_le_const _ _ _ _ fun e_h _ => ?_
    have hrest : ∀ i ∈ (decFROSTSignReq.decode reqWord).1,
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
    rw [hl, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩
    omega
  | none =>
    rw [hl, PMF.mem_support_map_iff] at h
    rcases h with ⟨c, _, heq⟩
    have hro' : (w, c) :: ro = ro' := congrArg Prod.snd heq
    rw [← hro']
    simp

private theorem runWith_frostLazyROM_mapM_length {width : ℕ} {α : Type}
    (qs : List α) (f : α → List Bool) {anws : List (List Bool)}
    {ro ro' : List (List Bool × BitString width)}
    (h : (anws, ro') ∈ (ProbOracleComp.runWith (frostLazyROM width)
      (qs.mapM fun i => List.take width <$> ProbOracleComp.query ((), f i)) ro).support) :
    ro'.length ≤ ro.length + qs.length := by
  induction qs generalizing anws ro with
  | nil =>
    simp only [List.mapM_nil, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩
    simp
  | cons q qs ih =>
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at h
    rcases h with ⟨⟨a₁, ro₁⟩, ⟨⟨c₁, ro₁'⟩, h₁, heq₁⟩, ⟨a₂, ro₂⟩, ha₂, heq₂⟩
    dsimp only [Prod.map, id_eq] at heq₁
    rcases Prod.mk.inj heq₁ with ⟨-, hro₁⟩
    rcases Prod.mk.inj heq₂ with ⟨-, hro₂⟩
    subst hro₁ hro₂
    have l₁ := frostLazyROM_step_length h₁
    have l₂ := ih (ro := ro₁') ha₂
    simp only [List.length_cons]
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
  · have hq := (frostQuorumValid_iff parties threshold (decFROSTSignReq.decode reqWord).1).mp
      (Bool.and_eq_true_iff.mp hv).1
    simp only [PMF.mem_support_bind_iff, frostRealUnifTail, PMF.mem_support_map_iff] at h
    rcases h with ⟨_, _, ⟨rhoBits, roBind⟩, hbind, ⟨cBits, ro''⟩, hsig, heq⟩
    have hro' : ro'' = ro' := congrArg (fun p => p.1.2) heq
    subst hro'
    have l₁ : roBind.length ≤ ro.length + (decFROSTSignReq.decode reqWord).1.length :=
      runWith_frostLazyROM_mapM_length (decFROSTSignReq.decode reqWord).1
        (fun i => F.frostBindPayload d pk i (decFROSTSignReq.decode reqWord).2.1 _) hbind
    have l₂ : ro''.length ≤ roBind.length + 1 := frostLazyROM_step_length hsig
    have hql := hq.2.2.2
    omega
  · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨-, rfl⟩, -⟩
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
    cases b <;> simp only [h₁, frostRealUnifFlag, PMF.mem_support_map_iff] at hx
    · rcases hx with ⟨⟨⟨a₁, ro₁⟩, hit⟩, hsup, heq⟩
      have hro' : ro' = ro₁ := (congrArg (fun p => p.2.1.1) heq).symm
      subst hro'
      have hlen := realUnifSignStep_length_le F d parties threshold width pk corrupt shares w hsup
      dsimp only [budget, δ]
      rw [← ENNReal.add_div]
      refine ENNReal.div_le_div_right ?_ _
      exact_mod_cast (show 2 * ro'.length ≤ 2 * ro.length + 2 * (parties + 1) by omega)
    · rcases hx with ⟨⟨a₁, ro₁⟩, hsup, heq⟩
      have hro' : ro' = ro₁ := (congrArg (fun p => p.2.1.1) heq).symm
      subst hro'
      have hlen := frostLazyROM_step_length hsup
      dsimp only [budget, δ]
      rw [← ENNReal.add_div]
      refine ENNReal.div_le_div_right ?_ _
      exact_mod_cast (show 2 * ro'.length ≤ 2 * ro.length + 2 * (parties + 1) by omega)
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
    cases b <;> simp only [h₁, frostRealUnifFlag, PMF.mem_support_map_iff] at hx
    · rcases hx with ⟨⟨⟨_, _⟩, hit⟩, _, heq⟩
      have := congrArg (fun p => p.2.2) heq; simpa using this.symm
    · rcases hx with ⟨⟨_, _⟩, _, heq⟩
      have := congrArg (fun p => p.2.2) heq; simpa using this.symm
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

/-! ### 4. Native two-pass forking discrete-logarithm adversary -/

private abbrev FROSTForkEntry := List Bool × Bool × ℕ

private abbrev encFROSTForkEntry : FROSTForkEntry ↪ List Bool :=
  encProd encBits (encProd encBool encUnary)

private abbrev FROSTSimBundle := List Bool × List (ℕ × ℕ)

private abbrev encFROSTSimBundle : FROSTSimBundle ↪ List Bool :=
  encProd encBits (encList (encProd encNat encNat))

private abbrev FROSTForkBanks := List (List Bool) × List FROSTSimBundle

private abbrev encFROSTForkBanks : FROSTForkBanks ↪ List Bool :=
  encProd (encList encBits) (encList encFROSTSimBundle)

private abbrev FROSTForkState := List FROSTForkEntry × List (List Bool) × ℕ × ℕ

private abbrev encFROSTForkState : FROSTForkState ↪ List Bool :=
  encProd (encList encFROSTForkEntry) (encProd (encList encBits) (encProd encUnary encUnary))

private abbrev FROSTForkStatic :=
  F.Desc × ℕ × ℕ × ℕ × List Bool × List (List Bool) × List ℕ

private abbrev encFROSTForkStatic : FROSTForkStatic F ↪ List Bool :=
  encProd F.encDesc (encProd encUnary (encProd encUnary (encProd encUnary
    (encProd encBits (encProd (encList encBits) (encList encNat))))))

private abbrev FROSTForkCaller :=
  (ℕ × List Bool × List Bool) × FROSTForkStatic F × FROSTForkBanks

private abbrev encFROSTForkCaller : FROSTForkCaller F ↪ List Bool :=
  encProd (encProd encUnary (encProd encBits encBits))
    (encProd (encFROSTForkStatic F) encFROSTForkBanks)

private noncomputable def frostSampleSimBundle (n : ℕ) (d : F.Desc)
    (parties width : ℕ) : ProbComp FROSTSimBundle := do
  let cBits ← BitString.sampleList width
  let pairs ← OracleComp.replicate parties do
    let uN ← F.sampleExp n d
    let eN ← F.sampleExp n d
    return (uN % F.order d, eN % F.order d)
  return (cBits, pairs)

private theorem isPPTOn_frostSampleSimBundle :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary)))
      encFROSTSimBundle
      (fun x : ℕ × F.Desc × ℕ × ℕ =>
        F.frostSampleSimBundle x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hc : IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))) encBits
      fun x : ℕ × F.Desc × ℕ × ℕ => BitString.sampleList x.2.2.2 :=
    ComputableInPolyTime.sampleList (by fun_prop)
  have hpair : IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary)))
      (encProd encNat encNat) fun x : ℕ × F.Desc × ℕ × ℕ => do
      let uN ← F.sampleExp x.1 x.2.1
      let eN ← F.sampleExp x.1 x.2.1
      return (uN % F.order x.2.1, eN % F.order x.2.1) := by
    refine IsPPTOn.bind_with (F.isPPTOn_sampleExp
      (show ComputableInPolyTime (fun x : ℕ × F.Desc × ℕ × ℕ => x.1) _ encUnary by fun_prop)
      (show ComputableInPolyTime (fun x : ℕ × F.Desc × ℕ × ℕ => x.2.1) _ F.encDesc by fun_prop)) ?_
    refine IsPPTOn.bind_with (F.isPPTOn_sampleExp
      (show ComputableInPolyTime (fun y : (ℕ × F.Desc × ℕ × ℕ) × ℕ => y.1.1) _ encUnary by fun_prop)
      (show ComputableInPolyTime (fun y : (ℕ × F.Desc × ℕ × ℕ) × ℕ => y.1.2.1) _ F.encDesc by
        fun_prop)) ?_
    have hq : ComputableInPolyTime
        (fun y : ((ℕ × F.Desc × ℕ × ℕ) × ℕ) × ℕ => F.order y.1.1.2.1)
        (encProd (encProd (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary)))
          encNat) encNat) encNat :=
      F.computableInPolyTime_order.comp (by fun_prop)
    have hm₁ := ComputableInPolyTime.binary_mod' (show ComputableInPolyTime
      (fun y : ((ℕ × F.Desc × ℕ × ℕ) × ℕ) × ℕ => y.1.2) _ encNat by fun_prop) hq
    have hm₂ := ComputableInPolyTime.binary_mod' (show ComputableInPolyTime
      (fun y : ((ℕ × F.Desc × ℕ × ℕ) × ℕ) × ℕ => y.2) _ encNat by fun_prop) hq
    exact (hm₁.prod hm₂).isPPTOn
  have hpairs := IsPPTOn.replicate hpair
    (show ComputableInPolyTime (fun x : ℕ × F.Desc × ℕ × ℕ => x.2.2.1) _ encUnary by fun_prop)
  refine hc.bind_with ?_
  have hpairs' := hpairs.preprocess (show ComputableInPolyTime
    (fun y : (ℕ × F.Desc × ℕ × ℕ) × List Bool => y.1)
    (encProd (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))) encBits)
    (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))) by fun_prop)
  refine hpairs'.bind_with ?_
  exact ComputableInPolyTime.isPPTOn (by fun_prop)

private def frostROLookupWord (banks : FROSTForkBanks) (isAnswer : Bool) (idx : ℕ) :
    List Bool :=
  if isAnswer then banks.1.getD idx [] else (banks.2.getD idx ([], [])).1

private theorem computableInPolyTime_frostROLookupWord :
    ComputableInPolyTime
      (fun x : FROSTForkBanks × Bool × ℕ => frostROLookupWord x.1 x.2.1 x.2.2)
      (encProd encFROSTForkBanks (encProd encBool encUnary)) encBits := by
  have ha : ComputableInPolyTime (fun x : FROSTForkBanks × Bool × ℕ => x.1.1.getD x.2.2 [])
      (encProd encFROSTForkBanks (encProd encBool encUnary)) encBits :=
    ComputableInPolyTime.listGetDWithInput
      (show ComputableInPolyTime (fun x : FROSTForkBanks × Bool × ℕ => x.1.1) _
        (encList encBits) by fun_prop)
      (show ComputableInPolyTime (fun x : FROSTForkBanks × Bool × ℕ => x.2.2) _ encUnary by
        fun_prop) []
  have hb : ComputableInPolyTime
      (fun x : FROSTForkBanks × Bool × ℕ => (x.1.2.getD x.2.2 ([], [])).1)
      (encProd encFROSTForkBanks (encProd encBool encUnary)) encBits := by
    have hget := ComputableInPolyTime.listGetDWithInput
      (show ComputableInPolyTime (fun x : FROSTForkBanks × Bool × ℕ => x.1.2)
        (encProd encFROSTForkBanks (encProd encBool encUnary))
        (encList encFROSTSimBundle) by fun_prop)
      (show ComputableInPolyTime (fun x : FROSTForkBanks × Bool × ℕ => x.2.2) _ encUnary by
        fun_prop) ([], [])
    exact (ComputableInPolyTime.fst encBits (encList (encProd encNat encNat))).comp hget
  exact ComputableInPolyTime.ite' (by fun_prop) ha hb

private def frostROStep (banks : FROSTForkBanks) (word : List Bool)
    (roCache : List FROSTForkEntry) (nextIdx : ℕ) :
    List Bool × List FROSTForkEntry × ℕ :=
  match roCache.lookup word with
  | some tag => (frostROLookupWord banks tag.1 tag.2, roCache, nextIdx)
  | none =>
    match banks.1[nextIdx]? with
    | some ans => (ans, (word, (true, nextIdx)) :: roCache, nextIdx + 1)
    | none => ([], roCache, nextIdx)

private theorem computableInPolyTime_frostROStep :
    ComputableInPolyTime
      (fun x : FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ =>
        frostROStep x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd encFROSTForkBanks (encProd encBits (encProd (encList encFROSTForkEntry) encUnary)))
      (encProd encBits (encProd (encList encFROSTForkEntry) encUnary)) := by
  have hlook : ComputableInPolyTime
      (fun x : FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ => x.2.2.1.lookup x.2.1)
      (encProd encFROSTForkBanks (encProd encBits (encProd (encList encFROSTForkEntry) encUnary)))
      (encSilentOption (encProd encBool encUnary)) :=
    ComputableInPolyTime.listLookup_with (by fun_prop) (by fun_prop)
  have hhit : ComputableInPolyTime
      (fun p : (FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ) × (Bool × ℕ) =>
        (frostROLookupWord p.1.1 p.2.1 p.2.2, p.1.2.2.1, p.1.2.2.2))
      (encProd (encProd encFROSTForkBanks
        (encProd encBits (encProd (encList encFROSTForkEntry) encUnary)))
        (encProd encBool encUnary))
      (encProd encBits (encProd (encList encFROSTForkEntry) encUnary)) :=
    (computableInPolyTime_frostROLookupWord.comp
      (show ComputableInPolyTime
        (fun p : (FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ) × (Bool × ℕ) =>
          (p.1.1, p.2)) _ (encProd encFROSTForkBanks (encProd encBool encUnary)) by fun_prop)).prod
      (by fun_prop)
  have hget : ComputableInPolyTime
      (fun x : FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ => x.1.1[x.2.2.2]?)
      (encProd encFROSTForkBanks (encProd encBits (encProd (encList encFROSTForkEntry) encUnary)))
      (encOption encBits) :=
    ComputableInPolyTime.getElem? (by fun_prop) (by fun_prop)
  have hnone : ComputableInPolyTime
      (fun x : FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ =>
        (([] : List Bool), x.2.2.1, x.2.2.2))
      (encProd encFROSTForkBanks (encProd encBits (encProd (encList encFROSTForkEntry) encUnary)))
      (encProd encBits (encProd (encList encFROSTForkEntry) encUnary)) := by fun_prop
  have hsome : ComputableInPolyTime
      (fun p : (FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ) × List Bool =>
        (p.2, (p.1.2.1, (true, p.1.2.2.2)) :: p.1.2.2.1, p.1.2.2.2 + 1))
      (encProd (encProd encFROSTForkBanks
        (encProd encBits (encProd (encList encFROSTForkEntry) encUnary))) encBits)
      (encProd encBits (encProd (encList encFROSTForkEntry) encUnary)) := by fun_prop
  have hmiss := ComputableInPolyTime.optionElimWithInput
    (body := fun x ans => (ans, (x.2.1, (true, x.2.2.2)) :: x.2.2.1, x.2.2.2 + 1))
    hget hnone hsome
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun x tag => (frostROLookupWord x.1 tag.1 tag.2, x.2.2.1, x.2.2.2))
    hlook hmiss hhit).of_enc_eq fun x => by
    rcases x with ⟨banks, word, roCache, nextIdx⟩
    dsimp only [frostROStep]
    cases roCache.lookup word with
    | some tag => rfl
    | none => cases banks.1[nextIdx]? <;> rfl

private abbrev FROSTBindPar :=
  F.Desc × List Bool × List Bool × List (ℕ × FROSTCommitWord) × FROSTForkBanks ×
    List FROSTForkEntry × ℕ

private abbrev encFROSTBindPar : FROSTBindPar F ↪ List Bool :=
  encProd F.encDesc (encProd encBits (encProd encBits (encProd
    (encList (encProd encNat encFROSTCommitWord))
    (encProd encFROSTForkBanks (encProd (encList encFROSTForkEntry) encUnary)))))

private abbrev FROSTBindAcc := List (List Bool) × List FROSTForkEntry × ℕ

private abbrev encFROSTBindAcc : FROSTBindAcc ↪ List Bool :=
  encProd (encList encBits) (encProd (encList encFROSTForkEntry) encUnary)

private def frostBindStep (par : FROSTBindPar F) (acc : FROSTBindAcc) (i : ℕ) : FROSTBindAcc :=
  let (d, pk, msg, commitsB, banks, roCache, maxRhos) := par
  if acc.1.length < maxRhos then
    let pt := F.frostBindPayload d pk i msg commitsB
    match (acc.2.1 ++ roCache).lookup pt with
    | some tag => (frostROLookupWord banks tag.1 tag.2 :: acc.1, acc.2.1, acc.2.2)
    | none =>
      match banks.1[acc.2.2]? with
      | some ans => (ans :: acc.1, (pt, (true, acc.2.2)) :: acc.2.1, acc.2.2 + 1)
      | none => ([] :: acc.1, acc.2.1, acc.2.2)
  else acc

private def frostBindFold (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (banks : FROSTForkBanks)
    (roCache : List FROSTForkEntry) (nextIdx : ℕ) (quorum : List ℕ) : FROSTBindAcc :=
  let res := quorum.foldl
    (F.frostBindStep (d, pk, msg, commitsB, banks, roCache, quorum.length)) ([], [], nextIdx)
  (res.1.reverse, res.2.1, res.2.2)

private theorem computableInPolyTime_frostBindStep_miss :
    ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ =>
        (p.1.1.2.2.2.2.1.1[p.1.2.2.2]?).elim
          (([] :: p.1.2.1 : List (List Bool)), p.1.2.2.1, p.1.2.2.2)
          fun w =>
            (w :: p.1.2.1,
              (F.frostBindPayload p.1.1.1 p.1.1.2.1 p.2 p.1.1.2.2.1 p.1.1.2.2.2.1,
                (true, p.1.2.2.2)) :: p.1.2.2.1,
              p.1.2.2.2 + 1))
      (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat) encFROSTBindAcc := by
  have hpt : ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ =>
        F.frostBindPayload p.1.1.1 p.1.1.2.1 p.2 p.1.1.2.2.1 p.1.1.2.2.2.1)
      (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat) encBits :=
    F.computableInPolyTime_frostBindPayload (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)
  have hget : ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ => p.1.1.2.2.2.2.1.1[p.1.2.2.2]?)
      (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat) (encOption encBits) :=
    ComputableInPolyTime.getElem? (by fun_prop) (by fun_prop)
  have hnone : ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ =>
        (([] :: p.1.2.1 : List (List Bool)), p.1.2.2.1, p.1.2.2.2))
      (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat) encFROSTBindAcc := by
    fun_prop
  have hsome : ComputableInPolyTime
      (fun q : ((FROSTBindPar F × FROSTBindAcc) × ℕ) × List Bool =>
        (q.2 :: q.1.1.2.1,
          (F.frostBindPayload q.1.1.1.1 q.1.1.1.2.1 q.1.2 q.1.1.1.2.2.1 q.1.1.1.2.2.2.1,
            (true, q.1.1.2.2.2)) :: q.1.1.2.2.1,
          q.1.1.2.2.2 + 1))
      (encProd (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat) encBits)
      encFROSTBindAcc := by
    have hptq : ComputableInPolyTime
        (fun q : ((FROSTBindPar F × FROSTBindAcc) × ℕ) × List Bool =>
          F.frostBindPayload q.1.1.1.1 q.1.1.1.2.1 q.1.2 q.1.1.1.2.2.1 q.1.1.1.2.2.2.1)
        (encProd (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat) encBits)
        encBits := hpt.comp (by fun_prop)
    exact (ComputableInPolyTime.cons' (by fun_prop) (by fun_prop)).prod (by fun_prop)
  exact ComputableInPolyTime.optionElimWithInput hget hnone hsome

private theorem computableInPolyTime_frostBindStep :
    ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ => F.frostBindStep p.1.1 p.1.2 p.2)
      (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat) encFROSTBindAcc := by
  have hpt : ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ =>
        F.frostBindPayload p.1.1.1 p.1.1.2.1 p.2 p.1.1.2.2.1 p.1.1.2.2.2.1)
      (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat) encBits :=
    F.computableInPolyTime_frostBindPayload (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)
  have htab : ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ => p.1.2.2.1 ++ p.1.1.2.2.2.2.2.1)
      (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat)
      (encList encFROSTForkEntry) :=
    (ComputableInPolyTime.listAppend encFROSTForkEntry).comp
      (show ComputableInPolyTime
        (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ => (p.1.2.2.1, p.1.1.2.2.2.2.2.1)) _
        (encProd (encList encFROSTForkEntry) (encList encFROSTForkEntry)) by fun_prop)
  have hlook := ComputableInPolyTime.listLookup_with htab hpt
  have hhit : ComputableInPolyTime
      (fun q : ((FROSTBindPar F × FROSTBindAcc) × ℕ) × (Bool × ℕ) =>
        (frostROLookupWord q.1.1.1.2.2.2.2.1 q.2.1 q.2.2 :: q.1.1.2.1,
          q.1.1.2.2.1, q.1.1.2.2.2))
      (encProd (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat)
        (encProd encBool encUnary)) encFROSTBindAcc :=
    (ComputableInPolyTime.cons' (computableInPolyTime_frostROLookupWord.comp
      (show ComputableInPolyTime
        (fun q : ((FROSTBindPar F × FROSTBindAcc) × ℕ) × (Bool × ℕ) =>
          (q.1.1.1.2.2.2.2.1, q.2)) _
        (encProd encFROSTForkBanks (encProd encBool encUnary)) by fun_prop))
      (by fun_prop)).prod (by fun_prop)
  have hbody := ComputableInPolyTime.optionElimWithInput
    (body := fun q tag => (frostROLookupWord q.1.1.2.2.2.2.1 tag.1 tag.2 :: q.1.2.1,
      q.1.2.2.1, q.1.2.2.2))
    hlook F.computableInPolyTime_frostBindStep_miss hhit
  have hlt : ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ =>
        decide (p.1.2.1.length < p.1.1.2.2.2.2.2.2))
      (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat) encBool := by fun_prop
  have hid : ComputableInPolyTime (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ => p.1.2)
      (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat) encFROSTBindAcc := by
    fun_prop
  exact (ComputableInPolyTime.ite' hlt hbody hid).of_enc_eq fun p => by
    obtain ⟨⟨⟨d, pk, msg, commitsB, banks, roCache, maxRhos⟩, acc⟩, i⟩ := p
    dsimp only [frostBindStep]
    by_cases hlt' : acc.1.length < maxRhos
    · simp only [hlt', decide_true, ↓reduceIte]
      cases (acc.2.1 ++ roCache).lookup (F.frostBindPayload d pk i msg commitsB) with
      | some tag => rfl
      | none => cases banks.1[acc.2.2]? <;> rfl
    · simp only [hlt', decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem length_encList_append {α : Type*} (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList enc (l₁ ++ l₂)).length = (encList enc l₁).length + (encList enc l₂).length := by
  simp only [length_encList, List.map_append, List.sum_append]

private def frostBindInv {γ : Type} (d : γ → F.Desc) (pk msg : γ → List Bool)
    (commitsB : γ → List (ℕ × FROSTCommitWord)) (banks : γ → FROSTForkBanks)
    (nextIdx : γ → ℕ) (quorum : γ → List ℕ) (x : γ) (acc : FROSTBindAcc) : Prop :=
  acc.1.length ≤ (quorum x).length ∧
    acc.2.1.length ≤ acc.1.length ∧
    acc.2.2 ≤ max (nextIdx x) (banks x).1.length ∧
    (∀ w ∈ acc.1, w.length ≤ (encFROSTForkBanks (banks x)).length) ∧
    (∀ e ∈ acc.2.1, e.2.1 = true ∧ e.2.2 < (banks x).1.length ∧
      ∃ i ∈ quorum x, e.1 = F.frostBindPayload (d x) (pk x) i (msg x) (commitsB x))

private theorem frostROLookupWord_length_le (banks : FROSTForkBanks) (isAnswer : Bool) (idx : ℕ) :
    (frostROLookupWord banks isAnswer idx).length ≤ (encFROSTForkBanks banks).length := by
  dsimp only [encFROSTForkBanks, encFROSTSimBundle]
  rw [length_encProd]
  unfold frostROLookupWord
  split_ifs
  · refine le_trans ?_ (Nat.le_add_right _ _)
    rw [List.getD_eq_getElem?_getD]
    cases hg : banks.1[idx]? with
    | none => simp
    | some w' =>
      have hw := length_le_encList_of_mem encBits (List.mem_of_getElem? hg)
      simp only [Option.getD_some, encBits_apply] at hw ⊢
      omega
  · refine le_trans ?_ (Nat.le_add_left _ _)
    rw [List.getD_eq_getElem?_getD]
    cases hg : banks.2[idx]? with
    | none => simp
    | some b' =>
      have hb' := length_le_encList_of_mem encFROSTSimBundle (List.mem_of_getElem? hg)
      dsimp only [encFROSTSimBundle] at hb'
      rw [length_encProd] at hb'
      simp only [Option.getD_some, encBits_apply] at hb' ⊢
      omega

private theorem frostBindStep_inv {γ : Type} (d : γ → F.Desc) (pk msg : γ → List Bool)
    (commitsB : γ → List (ℕ × FROSTCommitWord)) (banks : γ → FROSTForkBanks)
    (roCache : γ → List FROSTForkEntry) (nextIdx : γ → ℕ) (quorum : γ → List ℕ)
    (x : γ) (acc : FROSTBindAcc) {a : ℕ} (ha : a ∈ quorum x)
    (hacc : F.frostBindInv d pk msg commitsB banks nextIdx quorum x acc) :
    F.frostBindInv d pk msg commitsB banks nextIdx quorum x
      (F.frostBindStep (d x, pk x, msg x, commitsB x, banks x, roCache x, (quorum x).length)
        acc a) := by
  rcases hacc with ⟨h1, h2, h3, h4, h5⟩
  dsimp only [frostBindStep]
  split_ifs with hlt
  · cases hlook : (acc.2.1 ++ roCache x).lookup
        (F.frostBindPayload (d x) (pk x) a (msg x) (commitsB x)) with
    | some tag =>
      refine ⟨by simpa using hlt, by simpa using h2.trans (Nat.le_succ _), h3, ?_, h5⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact frostROLookupWord_length_le (banks x) tag.1 tag.2
      · exact h4 w hw
    | none =>
      cases hget : (banks x).1[acc.2.2]? with
      | none =>
        refine ⟨by simpa using hlt, by simpa using h2.trans (Nat.le_succ _), h3, ?_, h5⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · simp
        · exact h4 w hw
      | some ans =>
        have hltBank : acc.2.2 < (banks x).1.length := (List.getElem?_eq_some_iff.mp hget).1
        refine ⟨by simpa using hlt, by simpa using h2, le_trans hltBank (le_max_right _ _), ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · have ha' := length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
            dsimp only [encFROSTForkBanks]
            rw [length_encProd]
            simp only [encBits_apply] at ha'
            omega
          · exact h4 w hw
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨rfl, hltBank, a, ha, rfl⟩
          · exact h5 e he
  · exact ⟨h1, h2, h3, h4, h5⟩

private theorem frostBindAcc_length_le {γ : Type} (d : γ → F.Desc) (pk msg : γ → List Bool)
    (commitsB : γ → List (ℕ × FROSTCommitWord)) (banks : γ → FROSTForkBanks)
    (nextIdx : γ → ℕ) (quorum : γ → List ℕ) (x : γ) (acc : FROSTBindAcc)
    (hacc : F.frostBindInv d pk msg commitsB banks nextIdx quorum x acc) :
    (encFROSTBindAcc acc).length ≤
      2 * ((quorum x).length * (2 * (encFROSTForkBanks (banks x)).length + 1)) + 1 +
        (2 * ((quorum x).length * (2 * (2 * (encList encBits ((quorum x).map fun i =>
          F.frostBindPayload (d x) (pk x) i (msg x) (commitsB x))).length + 1 +
            (2 * 1 + 1 + (encFROSTForkBanks (banks x)).length)) + 1)) + 1 +
          (nextIdx x + (encFROSTForkBanks (banks x)).length)) := by
  rcases hacc with ⟨h1, h2, h3, h4, h5⟩
  set pts := (quorum x).map fun i => F.frostBindPayload (d x) (pk x) i (msg x) (commitsB x)
  have hbLen : (banks x).1.length ≤ (encFROSTForkBanks (banks x)).length := by
    have := length_le_length_encList encBits (banks x).1
    dsimp only [encFROSTForkBanks]
    rw [length_encProd]
    omega
  have hwSum : (encList encBits acc.1).length ≤
      (quorum x).length * (2 * (encFROSTForkBanks (banks x)).length + 1) := by
    rw [length_encList]
    have hm : (acc.1.map fun a => 2 * (encBits a).length + 1).sum ≤
        acc.1.length * (2 * (encFROSTForkBanks (banks x)).length + 1) :=
      Cslib.Tactic.CircuitBound.sum_map_le_length_mul fun w hw =>
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h4 w hw)) 1
    exact hm.trans (Nat.mul_le_mul_right _ h1)
  have heSum : (encList encFROSTForkEntry acc.2.1).length ≤
      (quorum x).length * (2 * (2 * (encList encBits pts).length + 1 +
        (2 * 1 + 1 + (encFROSTForkBanks (banks x)).length)) + 1) := by
    rw [length_encList]
    refine le_trans (Cslib.Tactic.CircuitBound.sum_map_le_length_mul (B := 2 * (2 *
      (encList encBits pts).length + 1 + (2 * 1 + 1 + (encFROSTForkBanks (banks x)).length)) + 1)
      fun e he => ?_) (Nat.mul_le_mul_right _ (h2.trans h1))
    rcases h5 e he with ⟨_, hidx, i, hi, heq⟩
    have hpt : e.1.length ≤ (encList encBits pts).length := by
      have hmem : e.1 ∈ pts := heq ▸ List.mem_map_of_mem hi
      simpa [encBits_apply] using length_le_encList_of_mem encBits hmem
    have hidx' : e.2.2 ≤ (encFROSTForkBanks (banks x)).length := le_trans hidx.le hbLen
    have hb1 : (encBool e.2.1).length ≤ 1 := by simp [encBool]
    dsimp only [encFROSTForkEntry]
    rw [length_encProd, length_encProd]
    simp only [encBits_apply, encUnary_apply, List.length_replicate]
    omega
  have hnLe : acc.2.2 ≤ nextIdx x + (encFROSTForkBanks (banks x)).length :=
    h3.trans (max_le (Nat.le_add_right _ _) (hbLen.trans (Nat.le_add_left _ _)))
  dsimp only [encFROSTBindAcc]
  rw [length_encProd, length_encProd]
  simp only [encUnary_apply, List.length_replicate]
  omega

private theorem computableInPolyTime_frostBindFold {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {pk msg : γ → List Bool}
    {commitsB : γ → List (ℕ × FROSTCommitWord)} {banks : γ → FROSTForkBanks}
    {roCache : γ → List FROSTForkEntry} {nextIdx : γ → ℕ} {quorum : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits)
    (hcom : ComputableInPolyTime commitsB encIn (encList (encProd encNat encFROSTCommitWord)))
    (hbanks : ComputableInPolyTime banks encIn encFROSTForkBanks)
    (hro : ComputableInPolyTime roCache encIn (encList encFROSTForkEntry))
    (hnext : ComputableInPolyTime nextIdx encIn encUnary)
    (hq : ComputableInPolyTime quorum encIn (encList encNat)) :
    ComputableInPolyTime
      (fun x => F.frostBindFold (d x) (pk x) (msg x) (commitsB x) (banks x)
        (roCache x) (nextIdx x) (quorum x))
      encIn encFROSTBindAcc := by
  have hpar : ComputableInPolyTime
      (fun x : γ => (d x, pk x, msg x, commitsB x, banks x, roCache x, (quorum x).length))
      encIn (encFROSTBindPar F) :=
    hd.prod (hpk.prod (hmsg.prod (hcom.prod (hbanks.prod
      (hro.prod (ComputableInPolyTime.length_list' hq))))))
  have hpts : ComputableInPolyTime
      (fun x => (quorum x).map fun i => F.frostBindPayload (d x) (pk x) i (msg x) (commitsB x))
      encIn (encList encBits) :=
    ComputableInPolyTime.mapWithInput hq
      (F.computableInPolyTime_frostBindPayload (hd.comp (by fun_prop)) (hpk.comp (by fun_prop))
        (by fun_prop) (hmsg.comp (by fun_prop)) (hcom.comp (by fun_prop)))
  have hb_q := (ComputableInPolyTime.length_list' hq).polyBounded_length
  have hb_bk := hbanks.polyBounded_length
  have hb_pts := hpts.polyBounded_length
  have hb_next := hnext.polyBounded_length
  have hsize : PolyBounded (fun x => (encIn x).length) fun x =>
      2 * ((quorum x).length * (2 * (encFROSTForkBanks (banks x)).length + 1)) + 1 +
        (2 * ((quorum x).length * (2 * (2 * (encList encBits ((quorum x).map fun i =>
          F.frostBindPayload (d x) (pk x) i (msg x) (commitsB x))).length + 1 +
            (2 * 1 + 1 + (encFROSTForkBanks (banks x)).length)) + 1)) + 1 +
          (nextIdx x + (encFROSTForkBanks (banks x)).length)) := by
    simp only [encUnary_apply, List.length_replicate] at hb_q hb_next
    exact ((PolyBounded.const 2 |>.mul (hb_q.mul ((PolyBounded.const 2 |>.mul hb_bk).add
      (PolyBounded.const 1)))).add (PolyBounded.const 1)).add
      (((PolyBounded.const 2 |>.mul (hb_q.mul ((PolyBounded.const 2 |>.mul
        (((PolyBounded.const 2 |>.mul hb_pts).add (PolyBounded.const 1)).add
          ((PolyBounded.const 3).add hb_bk))).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1)).add (hb_next.add hb_bk))
  have hinit : ComputableInPolyTime
      (fun x : γ => (([] : List (List Bool)), ([] : List FROSTForkEntry), nextIdx x))
      encIn encFROSTBindAcc :=
    (ComputableInPolyTime.const _).prod ((ComputableInPolyTime.const _).prod hnext)
  have hfold := ComputableInPolyTime.foldlWith_inv (encIn := encIn) (encA := encNat)
    (encB := encFROSTBindAcc) (encL := encList encNat) (encP := encFROSTBindPar F)
    hpar hq hinit (F.computableInPolyTime_frostBindStep)
    (F.frostBindInv d pk msg commitsB banks nextIdx quorum)
    (fun x => ⟨by simp, by simp, le_max_left _ _, by simp, by simp⟩)
    (fun x acc a ha hacc =>
      F.frostBindStep_inv d pk msg commitsB banks roCache nextIdx quorum x acc ha hacc)
    hsize
    (fun x acc hacc => F.frostBindAcc_length_le d pk msg commitsB banks nextIdx quorum x acc hacc)
  have hpost : ComputableInPolyTime (fun acc : FROSTBindAcc => (acc.1.reverse, acc.2))
      encFROSTBindAcc encFROSTBindAcc :=
    ((ComputableInPolyTime.listReverse encBits).comp
      (show ComputableInPolyTime (fun acc : FROSTBindAcc => acc.1)
        encFROSTBindAcc (encList encBits) by fun_prop)).prod
      (show ComputableInPolyTime (fun acc : FROSTBindAcc => acc.2)
        encFROSTBindAcc (encProd (encList encFROSTForkEntry) encUnary) by fun_prop)
  exact (hpost.comp hfold).of_enc_eq fun _ => rfl

private theorem lookup_zip_range' {α : Type*} (l : List α) (s i : ℕ) :
    ((List.range' s l.length).zip l).lookup (s + i) = l[i]? := by
  induction l generalizing s i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.lookup,
        beq_self_eq_true, Nat.add_zero, List.getElem?_cons_zero]
    | succ i =>
      rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.lookup]
      have hne : (s + (i + 1) == s) = false := beq_false_of_ne (by omega)
      rw [hne, List.getElem?_cons_succ, ← ih (s + 1) i, show s + 1 + i = s + (i + 1) from by omega]

private theorem computableInPolyTime_listGetDBinary {α γ : Type}
    {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} {idx : γ → ℕ} {fb : α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime idx encIn encNat) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) fb) encIn encA := by
  have hrng : ComputableInPolyTime
      (fun x => List.range (l x).length) encIn (encList encNat) :=
    ComputableInPolyTime.reencodeList
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length encA).comp hl))
      ComputableInPolyTime.unary_to_binary
  have hzip : ComputableInPolyTime
      (fun x => (List.range (l x).length).zip (l x))
      encIn (encList (encProd encNat encA)) :=
    (ComputableInPolyTime.zip encNat encA).comp (hrng.prod hl)
  have hlook := ComputableInPolyTime.listLookup_with hzip hi
  refine (ComputableInPolyTime.optionGetDWithInput hlook (ComputableInPolyTime.const fb)).of_enc_eq
    fun x => ?_
  rw [List.getD_eq_getElem?_getD, List.range_eq_range',
    show ((List.range' 0 (l x).length).zip (l x)).lookup (idx x) = (l x)[idx x]? from by
      simpa using lookup_zip_range' (l x) 0 (idx x)]

private theorem computableInPolyTime_frostSimCommitsB {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {quorum corrupt : α → List ℕ} {vks : α → List (List Bool)}
    {cc : α → List (ℕ × FROSTCommitWord)} {hn : α → List (ℕ × ℕ × ℕ)} {cNat : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hvks : ComputableInPolyTime vks enc (encList encBits))
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat))))
    (hc : ComputableInPolyTime cNat enc encNat) :
    ComputableInPolyTime
      (fun a => F.frostSimCommitsB (d a) (quorum a) (corrupt a) (vks a) (cc a) (hn a) (cNat a))
      enc encFROSTCommitMap := by
  unfold frostSimCommitsB
  refine ComputableInPolyTime.mapWithInput hq ?_
  have hlook : ComputableInPolyTime (fun x : α × ℕ => (hn x.1).lookup x.2)
      (encProd enc encNat) (encSilentOption (encProd encNat encNat)) :=
    ComputableInPolyTime.listLookup_with (hhn.comp (by fun_prop)) (by fun_prop)
  have hmem : ComputableInPolyTime (fun x : α × ℕ => (corrupt x.1).contains x.2)
      (encProd enc encNat) encBool :=
    ComputableInPolyTime.contains (hcorr.comp (by fun_prop)) (by fun_prop)
  have hvk : ComputableInPolyTime (fun x : (α × ℕ) × (ℕ × ℕ) => (vks x.1.1).getD x.1.2 [])
      (encProd (encProd enc encNat) (encProd encNat encNat)) encBits :=
    computableInPolyTime_listGetDBinary (hvks.comp (by fun_prop))
      (show ComputableInPolyTime (fun x : (α × ℕ) × (ℕ × ℕ) => x.1.2) _ encNat by fun_prop)
  have hlam : ComputableInPolyTime
      (fun x : (α × ℕ) × (ℕ × ℕ) => frostLagrangeWeight (F.order (d x.1.1)) (quorum x.1.1) x.1.2)
      (encProd (encProd enc encNat) (encProd encNat encNat)) encNat :=
    F.computableInPolyTime_frostLagrangeWeight (hd.comp (by fun_prop)) (hq.comp (by fun_prop))
      (show ComputableInPolyTime (fun x : (α × ℕ) × (ℕ × ℕ) => x.1.2) _ encNat by fun_prop)
  have hm := ComputableInPolyTime.optionElimWithInput
    (fallback := fun x : α × ℕ => (x.2, ([], [])))
    (body := fun x de => (x.2, F.frostSimCommitPair (d x.1) ((vks x.1).getD x.2 []) de.1 de.2
      (frostLagrangeWeight (F.order (d x.1)) (quorum x.1) x.2) (cNat x.1)))
    hlook (by fun_prop)
    ((show ComputableInPolyTime (fun x : (α × ℕ) × (ℕ × ℕ) => x.1.2) _ encNat by fun_prop).prod
      (F.computableInPolyTime_frostSimCommitPair (hd.comp (by fun_prop))
        hvk (by fun_prop) (by fun_prop) hlam (hc.comp (by fun_prop))))
  exact ComputableInPolyTime.ite hmem (by fun_prop) hm

private theorem computableInPolyTime_frostSimReplies {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {corrupt : α → List ℕ}
    {commitsB : α → List (ℕ × FROSTCommitWord)} {hn : α → List (ℕ × ℕ × ℕ)}
    {rhoNats : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hcom : ComputableInPolyTime commitsB enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat))))
    (hrho : ComputableInPolyTime rhoNats enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => F.frostSimReplies (d a) (corrupt a) (commitsB a) (hn a) (rhoNats a))
      enc (encList encFROSTShareReply) := by
  unfold frostSimReplies
  have hfilt := computableInPolyTime_frostFilterCommits hcorr hcom hrho
  have hlook : ComputableInPolyTime
      (fun x : α × (ℕ × FROSTCommitWord) × ℕ => (hn x.1).lookup x.2.1.1)
      (encProd enc (encProd (encProd encNat encFROSTCommitWord) encNat))
      (encSilentOption (encProd encNat encNat)) :=
    ComputableInPolyTime.listLookup_with (hhn.comp (by fun_prop)) (by fun_prop)
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hq : ComputableInPolyTime
      (fun x : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) => F.order (d x.1.1))
      (encProd (encProd enc (encProd (encProd encNat encFROSTCommitWord) encNat))
        (encProd encNat encNat)) encNat :=
    F.computableInPolyTime_order.comp (hd.comp (by fun_prop))
  have hmul : ComputableInPolyTime
      (fun x : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) =>
        (x.2.1 + x.2.2 * x.1.2.2) % F.order (d x.1.1))
      (encProd (encProd enc (encProd (encProd encNat encFROSTCommitWord) encNat))
        (encProd encNat encNat)) encNat :=
    ComputableInPolyTime.binary_mod'
      (show ComputableInPolyTime
        (fun x : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) => x.2.1 + x.2.2 * x.1.2.2) _ encNat by
        fun_prop) hq
  have hz : ComputableInPolyTime
      (fun x : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) =>
        ((x.2.1 + x.2.2 * x.1.2.2) % F.order (d x.1.1)).bits)
      (encProd (encProd enc (encProd (encProd encNat encFROSTCommitWord) encNat))
        (encProd encNat encNat)) encBits :=
    ComputableInPolyTime.natBits.comp hmul
  exact ComputableInPolyTime.optionElimWithInput hlook
    (fallback := fun x : α × (ℕ × FROSTCommitWord) × ℕ => (x.2.1.1, x.2.1.2, []))
    (body := fun x de =>
      (x.2.1.1, x.2.1.2, ((de.1 + de.2 * x.2.2) % F.order (d x.1)).bits))
    (by fun_prop)
    ((show ComputableInPolyTime
        (fun x : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) => x.1.2.1.1) _ encNat by fun_prop).prod
      ((show ComputableInPolyTime
        (fun x : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) => x.1.2.1.2)
        _ encFROSTCommitWord by fun_prop).prod hz))

private def frostForkSignCore (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (parties threshold : ℕ) (pk : List Bool) (vks : List (List Bool)) (corrupt : List ℕ)
    (banks : FROSTForkBanks) (reqWord : List Bool) (state : FROSTForkState) :
    List Bool × FROSTForkState :=
  let req := decFROSTSignReq.decode reqWord
  if frostQuorumValid parties threshold req.1 &&
      F.frostCorruptCommitsValid isElem d corrupt req.1 req.2.2 then
    match banks.2[state.2.2.2]? with
    | none => (encSilentOption (encList encFROSTShareReply) none, state)
    | some bundle =>
      let cBits := bundle.1
      let cNat := ofBits cBits
      let honest := req.1.filter fun i => !corrupt.contains i
      let honestNonces := honest.zip bundle.2
      let commitsB := F.frostSimCommitsB d req.1 corrupt vks req.2.2 honestNonces cNat
      let bindRes := F.frostBindFold d pk req.2.1 commitsB banks state.1 state.2.2.1 req.1
      let rhoNats := bindRes.1.map ofBits
      let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
      let roCache' := bindRes.2.1 ++ state.1
      let sigPt := F.frostSigPayload d R pk req.2.1
      let roCache'' := if (roCache'.lookup sigPt).isSome then roCache'
        else (sigPt, (false, state.2.2.2)) :: roCache'
      let replies := F.frostSimReplies d corrupt commitsB honestNonces rhoNats
      (encSilentOption (encList encFROSTShareReply) (some replies),
        (roCache'', req.2.1 :: state.2.1, bindRes.2.2, state.2.2.2 + 1))
  else (encSilentOption (encList encFROSTShareReply) none, state)

private def frostForkSignSome (isElem : F.Desc × List Bool → Bool)
    (p : (FROSTForkStatic F × FROSTForkBanks × List Bool × FROSTForkState) × FROSTSimBundle) :
    List Bool × FROSTForkState :=
  let (d, _, _, _, pk, vks, corrupt) := p.1.1
  let banks := p.1.2.1
  let req := decFROSTSignReq.decode p.1.2.2.1
  let state := p.1.2.2.2
  let cNat := ofBits p.2.1
  let honestNonces := (req.1.filter fun i => !corrupt.contains i).zip p.2.2
  let commitsB := F.frostSimCommitsB d req.1 corrupt vks req.2.2 honestNonces cNat
  let bindRes := F.frostBindFold d pk req.2.1 commitsB banks state.1 state.2.2.1 req.1
  let rhoNats := bindRes.1.map ofBits
  let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
  let roCache' := bindRes.2.1 ++ state.1
  let sigPt := F.frostSigPayload d R pk req.2.1
  let roCache'' := (roCache'.lookup sigPt).elim
    ((sigPt, (false, state.2.2.2)) :: roCache') (fun _ => roCache')
  let replies := F.frostSimReplies d corrupt commitsB honestNonces rhoNats
  (encSilentOption (encList encFROSTShareReply) (some replies),
    (roCache'', req.2.1 :: state.2.1, bindRes.2.2, state.2.2.2 + 1))

private abbrev FROSTForkSignInput :=
  (FROSTForkStatic F × FROSTForkBanks × List Bool × FROSTForkState) × FROSTSimBundle

private abbrev encFROSTForkSignInput (F : PrimeOrderGroupFamily) :
    FROSTForkSignInput F ↪ List Bool :=
  encProd (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
    (encProd encBits encFROSTForkState))) encFROSTSimBundle

private theorem computableInPolyTime_frostForkReqCommitsB {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {reqWord : α → List Bool} {corrupt : α → List ℕ}
    {vks : α → List (List Bool)} {cBits : α → List Bool} {nonces : α → List (ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hreq : ComputableInPolyTime reqWord enc encBits)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hvks : ComputableInPolyTime vks enc (encList encBits))
    (hcBits : ComputableInPolyTime cBits enc encBits)
    (hnon : ComputableInPolyTime nonces enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime
      (fun a =>
        let req := decFROSTSignReq.decode (reqWord a)
        F.frostSimCommitsB (d a) req.1 (corrupt a) (vks a) req.2.2
          ((req.1.filter fun j => !(corrupt a).contains j).zip (nonces a)) (ofBits (cBits a)))
      enc encFROSTCommitMap := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hquor : ComputableInPolyTime (fun a => (decFROSTSignReq.decode (reqWord a)).1)
      enc (encList encNat) := by fun_prop
  have hcc : ComputableInPolyTime (fun a => (decFROSTSignReq.decode (reqWord a)).2.2)
      enc encFROSTCommitMap := by fun_prop
  have hm : ComputableInPolyTime (fun p : α × ℕ => !(corrupt p.1).contains p.2)
      (encProd enc encNat) encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains (hcorr.comp (by fun_prop)) (by fun_prop))
  have hhon := (ComputableInPolyTime.zip encNat (encProd encNat encNat)).comp
    ((ComputableInPolyTime.filterWithInput
      (test := fun a j => !(corrupt a).contains j) hquor hm).prod hnon)
  exact F.computableInPolyTime_frostSimCommitsB hd hquor hcorr hvks hcc hhon
    (ComputableInPolyTime.bitsToNat.comp hcBits)

private theorem computableInPolyTime_frostForkSignCommits :
    ComputableInPolyTime
      (fun p : FROSTForkSignInput F =>
        let req := decFROSTSignReq.decode p.1.2.2.1
        F.frostSimCommitsB p.1.1.1 req.1 p.1.1.2.2.2.2.2.2 p.1.1.2.2.2.2.2.1 req.2.2
          ((req.1.filter fun j => !p.1.1.2.2.2.2.2.2.contains j).zip p.2.2) (ofBits p.2.1))
      (encFROSTForkSignInput F) encFROSTCommitMap :=
  F.computableInPolyTime_frostForkReqCommitsB
    (show ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.1.1)
      (encFROSTForkSignInput F) F.encDesc by fun_prop)
    (show ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.2.2.1)
      (encFROSTForkSignInput F) encBits by fun_prop)
    (show ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.1.2.2.2.2.2.2)
      (encFROSTForkSignInput F) (encList encNat) by fun_prop)
    (show ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.1.2.2.2.2.2.1)
      (encFROSTForkSignInput F) (encList encBits) by fun_prop)
    (show ComputableInPolyTime (fun p : FROSTForkSignInput F => p.2.1)
      (encFROSTForkSignInput F) encBits by fun_prop)
    (show ComputableInPolyTime (fun p : FROSTForkSignInput F => p.2.2)
      (encFROSTForkSignInput F) (encList (encProd encNat encNat)) by fun_prop)

private theorem computableInPolyTime_frostForkSignBindFold :
    ComputableInPolyTime
      (fun p : FROSTForkSignInput F =>
        let req := decFROSTSignReq.decode p.1.2.2.1
        let commitsB := F.frostSimCommitsB p.1.1.1 req.1 p.1.1.2.2.2.2.2.2 p.1.1.2.2.2.2.2.1
          req.2.2 ((req.1.filter fun j => !p.1.1.2.2.2.2.2.2.contains j).zip p.2.2) (ofBits p.2.1)
        F.frostBindFold p.1.1.1 p.1.1.2.2.2.2.1 req.2.1 commitsB p.1.2.1
          p.1.2.2.2.1 p.1.2.2.2.2.2.1 req.1)
      (encFROSTForkSignInput F)
      (encProd (encList encBits) (encProd (encList encFROSTForkEntry) encUnary)) := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hd : ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.1.1)
      (encFROSTForkSignInput F) F.encDesc := by fun_prop
  have hpk : ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.1.2.2.2.2.1)
      (encFROSTForkSignInput F) encBits := by fun_prop
  have hmsg : ComputableInPolyTime
      (fun p : FROSTForkSignInput F => (decFROSTSignReq.decode p.1.2.2.1).2.1)
      (encFROSTForkSignInput F) encBits := by fun_prop
  have hquor : ComputableInPolyTime
      (fun p : FROSTForkSignInput F => (decFROSTSignReq.decode p.1.2.2.1).1)
      (encFROSTForkSignInput F) (encList encNat) := by fun_prop
  have hcom := F.computableInPolyTime_frostForkSignCommits
  exact F.computableInPolyTime_frostBindFold hd hpk hmsg hcom
    (show ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.2.1)
      (encFROSTForkSignInput F) encFROSTForkBanks by fun_prop)
    (show ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.2.2.2.1)
      (encFROSTForkSignInput F) (encList encFROSTForkEntry) by fun_prop)
    (show ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.2.2.2.2.2.1)
      (encFROSTForkSignInput F) encUnary by fun_prop)
    hquor

private theorem computableInPolyTime_frostForkSignRhos :
    ComputableInPolyTime
      (fun p : FROSTForkSignInput F =>
        let req := decFROSTSignReq.decode p.1.2.2.1
        let commitsB := F.frostSimCommitsB p.1.1.1 req.1 p.1.1.2.2.2.2.2.2 p.1.1.2.2.2.2.2.1
          req.2.2 ((req.1.filter fun j => !p.1.1.2.2.2.2.2.2.contains j).zip p.2.2) (ofBits p.2.1)
        (F.frostBindFold p.1.1.1 p.1.1.2.2.2.2.1 req.2.1 commitsB p.1.2.1
          p.1.2.2.2.1 p.1.2.2.2.2.2.1 req.1).1.map ofBits)
      (encFROSTForkSignInput F) (encList encNat) :=
  ComputableInPolyTime.mapWithInput
    ((ComputableInPolyTime.fst _ _).comp F.computableInPolyTime_frostForkSignBindFold)
    (ComputableInPolyTime.bitsToNat.comp (by fun_prop))

private theorem computableInPolyTime_frostForkSignBind
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) :
    ComputableInPolyTime
      (fun p : FROSTForkSignInput F =>
        let (d, _, _, _, pk, vks, corrupt) := p.1.1
        let banks := p.1.2.1
        let req := decFROSTSignReq.decode p.1.2.2.1
        let state := p.1.2.2.2
        let honestNonces := (req.1.filter fun i => !corrupt.contains i).zip p.2.2
        let commitsB := F.frostSimCommitsB d req.1 corrupt vks req.2.2 honestNonces (ofBits p.2.1)
        let bindRes := F.frostBindFold d pk req.2.1 commitsB banks state.1 state.2.2.1 req.1
        let rhoNats := bindRes.1.map ofBits
        let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
        let roCache' := bindRes.2.1 ++ state.1
        let sigPt := F.frostSigPayload d R pk req.2.1
        (roCache'.lookup sigPt).elim ((sigPt, (false, state.2.2.2)) :: roCache')
          fun _ => roCache')
      (encFROSTForkSignInput F) (encList encFROSTForkEntry) := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hd : ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.1.1)
      (encFROSTForkSignInput F) F.encDesc := by fun_prop
  have hpk : ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.1.2.2.2.2.1)
      (encFROSTForkSignInput F) encBits := by fun_prop
  have hmsg : ComputableInPolyTime
      (fun p : FROSTForkSignInput F => (decFROSTSignReq.decode p.1.2.2.1).2.1)
      (encFROSTForkSignInput F) encBits := by fun_prop
  have hcom := F.computableInPolyTime_frostForkSignCommits
  have hbind := F.computableInPolyTime_frostForkSignBindFold
  have hrho := F.computableInPolyTime_frostForkSignRhos
  have hcsnd : ComputableInPolyTime
      (fun p : FROSTForkSignInput F =>
        (let req := decFROSTSignReq.decode p.1.2.2.1
        F.frostSimCommitsB p.1.1.1 req.1 p.1.1.2.2.2.2.2.2 p.1.1.2.2.2.2.2.1 req.2.2
          ((req.1.filter fun j => !p.1.1.2.2.2.2.2.2.contains j).zip p.2.2)
          (ofBits p.2.1)).map Prod.snd)
      (encFROSTForkSignInput F) (encList encFROSTCommitWord) :=
    ComputableInPolyTime.mapWithInput hcom
      (show ComputableInPolyTime
        (fun q : FROSTForkSignInput F × (ℕ × FROSTCommitWord) => q.2.2)
        (encProd (encFROSTForkSignInput F) (encProd encNat encFROSTCommitWord))
        encFROSTCommitWord by fun_prop)
  have hR := F.computableInPolyTime_frostGroupCommitWord hisElem hmem hd
    ((ComputableInPolyTime.zip encFROSTCommitWord encNat).comp (hcsnd.prod hrho))
  have hro' := (ComputableInPolyTime.listAppend encFROSTForkEntry).comp
    (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hbind)).prod
      (show ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.2.2.2.1)
        _ (encList encFROSTForkEntry) by fun_prop))
  have hsigPt := F.computableInPolyTime_frostSigPayload hd hR hpk hmsg
  exact ComputableInPolyTime.optionElimWithInput (ComputableInPolyTime.listLookup_with hro' hsigPt)
    (ComputableInPolyTime.cons' (hsigPt.prod (by fun_prop)) hro') (hro'.comp (by fun_prop))

private theorem computableInPolyTime_frostForkSignHonestNonces :
    ComputableInPolyTime
      (fun p : FROSTForkSignInput F =>
        ((decFROSTSignReq.decode p.1.2.2.1).1.filter fun i =>
          !p.1.1.2.2.2.2.2.2.contains i).zip p.2.2)
      (encFROSTForkSignInput F) (encList (encProd encNat (encProd encNat encNat))) := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hquor : ComputableInPolyTime
      (fun p : FROSTForkSignInput F => (decFROSTSignReq.decode p.1.2.2.1).1)
      (encFROSTForkSignInput F) (encList encNat) := by fun_prop
  have hmF : ComputableInPolyTime
      (fun q : FROSTForkSignInput F × ℕ => !q.1.1.1.2.2.2.2.2.2.contains q.2)
      (encProd (encFROSTForkSignInput F) encNat) encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.contains (by fun_prop) (by fun_prop))
  exact (ComputableInPolyTime.zip encNat (encProd encNat encNat)).comp
    ((ComputableInPolyTime.filterWithInput
      (test := fun q i => !q.1.1.2.2.2.2.2.2.contains i) hquor hmF).prod
      (show ComputableInPolyTime (fun p : FROSTForkSignInput F => p.2.2)
        (encFROSTForkSignInput F) (encList (encProd encNat encNat)) by fun_prop))

private theorem computableInPolyTime_frostForkSignSome
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) :
    ComputableInPolyTime (F.frostForkSignSome isElem)
      (encFROSTForkSignInput F) (encProd encBits encFROSTForkState) := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hd : ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.1.1)
      (encFROSTForkSignInput F) F.encDesc := by fun_prop
  have hcorr : ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.1.2.2.2.2.2.2)
      (encFROSTForkSignInput F) (encList encNat) := by fun_prop
  have hmsg : ComputableInPolyTime
      (fun p : FROSTForkSignInput F => (decFROSTSignReq.decode p.1.2.2.1).2.1)
      (encFROSTForkSignInput F) encBits := by fun_prop
  have hbind := F.computableInPolyTime_frostForkSignBindFold
  have hrep := F.computableInPolyTime_frostSimReplies hd hcorr
    F.computableInPolyTime_frostForkSignCommits
    F.computableInPolyTime_frostForkSignHonestNonces F.computableInPolyTime_frostForkSignRhos
  have hro'' := F.computableInPolyTime_frostForkSignBind hisElem hmem
  have hnextIdx := (ComputableInPolyTime.snd (encList encFROSTForkEntry) encUnary).comp
    ((ComputableInPolyTime.snd (encList encBits) _).comp hbind)
  have hmsgs := ComputableInPolyTime.cons' hmsg (show ComputableInPolyTime
    (fun p : FROSTForkSignInput F => p.1.2.2.2.2.1) _ (encList encBits) by fun_prop)
  have hsidx : ComputableInPolyTime (fun p : FROSTForkSignInput F => p.1.2.2.2.2.2.2 + 1)
      (encFROSTForkSignInput F) encUnary := by fun_prop
  exact ((ComputableInPolyTime.encoding_comp (ComputableInPolyTime.optionSome _ |>.comp hrep))).prod
    (hro''.prod (hmsgs.prod (hnextIdx.prod hsidx))) |>.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_frostForkSignValid
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool) :
    ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × List Bool × FROSTForkState =>
        frostQuorumValid x.1.2.1 x.1.2.2.1 (decFROSTSignReq.decode x.2.2.1).1 &&
          F.frostCorruptCommitsValid isElem x.1.1 x.1.2.2.2.2.2.2
            (decFROSTSignReq.decode x.2.2.1).1 (decFROSTSignReq.decode x.2.2.1).2.2)
      (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
        (encProd encBits encFROSTForkState))) encBool := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hquor : ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × List Bool × FROSTForkState =>
        (decFROSTSignReq.decode x.2.2.1).1)
      (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
        (encProd encBits encFROSTForkState)))
      (encList encNat) := by fun_prop
  have hqv := computableInPolyTime_frostQuorumValid
    (show ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × List Bool × FROSTForkState => x.1.2.1)
      _ encUnary by fun_prop)
    (show ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × List Bool × FROSTForkState => x.1.2.2.1)
      _ encUnary by fun_prop) hquor
  have hccv := F.computableInPolyTime_frostCorruptCommitsValid hisElem
    (show ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × List Bool × FROSTForkState => x.1.1)
      _ F.encDesc by fun_prop)
    (show ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × List Bool × FROSTForkState =>
        x.1.2.2.2.2.2.2) _ (encList encNat) by fun_prop) hquor
    (show ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × List Bool × FROSTForkState =>
        (decFROSTSignReq.decode x.2.2.1).2.2) _ encFROSTCommitMap by fun_prop)
  exact ComputableInPolyTime.bool_and.comp (hqv.prod hccv)

private theorem computableInPolyTime_frostForkSignCore
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) :
    ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × List Bool × FROSTForkState =>
        F.frostForkSignCore isElem x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.2.1
          x.1.2.2.2.2.2.1 x.1.2.2.2.2.2.2 x.2.1 x.2.2.1 x.2.2.2)
      (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
        (encProd encBits encFROSTForkState)))
      (encProd encBits encFROSTForkState) := by
  have hvalid := F.computableInPolyTime_frostForkSignValid hisElem
  have hget : ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × List Bool × FROSTForkState =>
        x.2.1.2[x.2.2.2.2.2.2]?)
      (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
        (encProd encBits encFROSTForkState))) (encOption encFROSTSimBundle) :=
    ComputableInPolyTime.getElem? (by fun_prop) (by fun_prop)
  have hnone : ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × List Bool × FROSTForkState =>
        (encSilentOption (encList encFROSTShareReply) none, x.2.2.2))
      (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
        (encProd encBits encFROSTForkState))) (encProd encBits encFROSTForkState) := by fun_prop
  have hmatch := ComputableInPolyTime.optionElimWithInput hget hnone
    (body := fun x b => F.frostForkSignSome isElem (x, b))
    (F.computableInPolyTime_frostForkSignSome hisElem hmem)
  exact (ComputableInPolyTime.ite' hvalid hmatch hnone).of_enc_eq fun x => by
    rcases x with ⟨⟨d, parties, threshold, width, pk, vks, corrupt⟩, banks, reqWord, state⟩
    dsimp only [frostForkSignCore, frostForkSignSome]
    by_cases hv : (frostQuorumValid parties threshold (decFROSTSignReq.decode reqWord).1 &&
        F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode reqWord).1
          (decFROSTSignReq.decode reqWord).2.2) = true
    · simp only [hv, ↓reduceIte]
      cases banks.2[state.2.2.2]? with
      | none => rfl
      | some b =>
        dsimp only [Option.elim]
        cases hlk : ((F.frostBindFold _ _ _ _ _ _ _ _).2.1 ++ state.1).lookup _ <;> rfl
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]

private def frostForkStep (isElem : F.Desc × List Bool → Bool) (static : FROSTForkStatic F)
    (banks : FROSTForkBanks) (req : Bool × List Bool) (state : FROSTForkState) :
    List Bool × FROSTForkState :=
  let (d, parties, threshold, _, pk, vks, corrupt) := static
  if req.1 then
    let res := frostROStep banks req.2 state.1 state.2.2.1
    (res.1, (res.2.1, state.2.1, res.2.2, state.2.2.2))
  else
    F.frostForkSignCore isElem d parties threshold pk vks corrupt banks req.2 state

private theorem computableInPolyTime_frostForkStep
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) :
    ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × (Bool × List Bool) × FROSTForkState =>
        F.frostForkStep isElem x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
        (encProd (encProd encBool encBits) encFROSTForkState)))
      (encProd encBits encFROSTForkState) := by
  have hro := computableInPolyTime_frostROStep.comp
    (show ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × (Bool × List Bool) × FROSTForkState =>
        (x.2.1, x.2.2.1.2, x.2.2.2.1, x.2.2.2.2.2.1))
      (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
        (encProd (encProd encBool encBits) encFROSTForkState)))
      (encProd encFROSTForkBanks (encProd encBits (encProd (encList encFROSTForkEntry) encUnary)))
      by fun_prop)
  have htrue : ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × (Bool × List Bool) × FROSTForkState =>
        let res := frostROStep x.2.1 x.2.2.1.2 x.2.2.2.1 x.2.2.2.2.2.1
        (res.1, (res.2.1, x.2.2.2.2.1, res.2.2, x.2.2.2.2.2.2)))
      (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
        (encProd (encProd encBool encBits) encFROSTForkState)))
      (encProd encBits encFROSTForkState) :=
    (ComputableInPolyTime.fst _ _ |>.comp hro).prod
      ((ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.snd _ _ |>.comp hro)).prod
        ((by fun_prop : ComputableInPolyTime
          (fun x : FROSTForkStatic F × FROSTForkBanks × (Bool × List Bool) × FROSTForkState =>
            x.2.2.2.2.1) _ (encList encBits)).prod
          ((ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.snd _ _ |>.comp hro)).prod
            (by fun_prop))))
  have hfalse := (F.computableInPolyTime_frostForkSignCore hisElem hmem).comp
    (show ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × (Bool × List Bool) × FROSTForkState =>
        (x.1, x.2.1, x.2.2.1.2, x.2.2.2))
      (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
        (encProd (encProd encBool encBits) encFROSTForkState)))
      (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
        (encProd encBits encFROSTForkState))) by fun_prop)
  exact ComputableInPolyTime.ite' (by fun_prop) htrue hfalse

private def FROSTForkInvariant (banks : FROSTForkBanks) (state : FROSTForkState) : Prop :=
  state.2.2.1 ≤ banks.1.length ∧ state.2.2.2 ≤ banks.2.length

private theorem length_frostForkState_add (newEntries : List FROSTForkEntry)
    (newMsgs : List (List Bool)) (roCache : List FROSTForkEntry) (msgs : List (List Bool))
    (nextIdx simIdx nextIdx' simIdx' bound1 : ℕ) (h1 : nextIdx' ≤ nextIdx + bound1)
    (h2 : simIdx' ≤ simIdx + 1) :
    (encFROSTForkState (newEntries ++ roCache, newMsgs ++ msgs, nextIdx', simIdx')).length ≤
      (encFROSTForkState (roCache, msgs, nextIdx, simIdx)).length +
        (2 * (encList encFROSTForkEntry newEntries).length +
          2 * (encList encBits newMsgs).length + 2 * bound1 + 3) := by
  dsimp only [encFROSTForkState]
  simp only [length_encProd, length_encList_append, encUnary_apply, List.length_replicate]
  omega

private theorem frostBindFold_inv (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (banks : FROSTForkBanks)
    (roCache : List FROSTForkEntry) {nextIdx : ℕ} (quorum : List ℕ)
    (hnext : nextIdx ≤ banks.1.length) :
    let res := F.frostBindFold d pk msg commitsB banks roCache nextIdx quorum
    res.1.length ≤ quorum.length ∧
      res.2.1.length ≤ quorum.length ∧
      res.2.2 ≤ banks.1.length ∧
      (∀ w ∈ res.1, w.length ≤ (encFROSTForkBanks banks).length) ∧
      (∀ e ∈ res.2.1, e.2.1 = true ∧ e.2.2 < banks.1.length ∧
        ∃ i ∈ quorum, e.1 = F.frostBindPayload d pk i msg commitsB) := by
  let par : FROSTBindPar F := (d, pk, msg, commitsB, banks, roCache, quorum.length)
  have hfold : ∀ l : List ℕ, (∀ a ∈ l, a ∈ quorum) →
      F.frostBindInv (fun _ : Unit => d) (fun _ => pk) (fun _ => msg) (fun _ => commitsB)
        (fun _ => banks) (fun _ => nextIdx) (fun _ => quorum) ()
        (l.foldl (F.frostBindStep par) ([], [], nextIdx)) := by
    intro l hl
    have hinit : F.frostBindInv (fun _ : Unit => d) (fun _ => pk) (fun _ => msg) (fun _ => commitsB)
        (fun _ => banks) (fun _ => nextIdx) (fun _ => quorum) () ([], [], nextIdx) :=
      ⟨by simp, by simp, le_max_left _ _, by simp, by simp⟩
    induction l using List.reverseRecOn with
    | nil => exact hinit
    | append_singleton t a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact F.frostBindStep_inv (fun _ : Unit => d) (fun _ => pk) (fun _ => msg)
        (fun _ => commitsB) (fun _ => banks) (fun _ => roCache) (fun _ => nextIdx)
        (fun _ => quorum) () _ (hl a (by simp)) (ih fun b hb => hl b (by simp [hb]))
  rcases hfold quorum (fun _ h => h) with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨by simpa [frostBindFold] using h1, by simpa [frostBindFold] using h2.trans h1,
    by simpa [frostBindFold, max_eq_right hnext] using h3, ?_, h5⟩
  intro w hw
  exact h4 w (by simpa [frostBindFold] using hw)

private theorem frostForkStep_ro_growth (caller : FROSTForkCaller F) (word : List Bool)
    (state : FROSTForkState) (isElem : F.Desc × List Bool → Bool)
    (hinv : FROSTForkInvariant caller.2.2 state) :
    FROSTForkInvariant caller.2.2
        (F.frostForkStep isElem caller.2.1 caller.2.2 (true, word) state).2 ∧
    (encFROSTForkState (F.frostForkStep isElem caller.2.1 caller.2.2 (true, word) state).2).length ≤
      (encFROSTForkState state).length +
        100 * ((encProd (encFROSTForkCaller F) encBits (caller, word)).length + 1) := by
  rcases hinv with ⟨hs1, hs2⟩
  set N := (encProd (encFROSTForkCaller F) encBits (caller, word)).length
  have hBanksN : (encFROSTForkBanks caller.2.2).length ≤ N := by
    have hcaller : (encFROSTForkCaller F caller).length ≤ N := by
      dsimp only [N]
      conv_rhs => rw [length_encProd]
      dsimp only
      omega
    dsimp only [encFROSTForkCaller] at hcaller
    conv_lhs at hcaller => rw [length_encProd]
    have h2 : (encProd (encFROSTForkStatic F) encFROSTForkBanks caller.2).length ≤ N := by omega
    conv_lhs at h2 => rw [length_encProd]
    omega
  have hReqN : word.length ≤ N := by
    dsimp only [N]
    conv_rhs => rw [length_encProd]
    simp only [encBits_apply]
    omega
  simp only [frostForkStep, ite_true, frostROStep]
  cases state.1.lookup word with
  | some _ => exact ⟨⟨hs1, hs2⟩, Nat.le_add_right _ _⟩
  | none =>
    cases hg : caller.2.2.1[state.2.2.1]? with
    | none => exact ⟨⟨hs1, hs2⟩, Nat.le_add_right _ _⟩
    | some _ =>
      have hlt : state.2.2.1 < caller.2.2.1.length := (List.getElem?_eq_some_iff.mp hg).1
      refine ⟨⟨hlt, hs2⟩, ?_⟩
      have h1e := length_frostForkState_add [(word, (true, state.2.2.1))] []
        state.1 state.2.1 state.2.2.1 state.2.2.2 (state.2.2.1 + 1) state.2.2.2 1
        (by omega) (by omega)
      have hidxN : state.2.2.1 ≤ N := le_trans hlt.le (le_trans (length_le_length_encList encBits _)
        (by dsimp only [encFROSTForkBanks] at hBanksN
            conv_lhs at hBanksN => rw [length_encProd]
            omega))
      have hE : (encFROSTForkEntry (word, (true, state.2.2.1))).length ≤ 4 * N + 10 := by
        dsimp only [encFROSTForkEntry]; rw [length_encProd, length_encProd]
        have : (encBool true).length ≤ 1 := by simp [encBool]
        simp only [encBits_apply, encUnary_apply, List.length_replicate]; omega
      have hLE : (encList encFROSTForkEntry [(word, (true, state.2.2.1))]).length =
          2 * (encFROSTForkEntry (word, (true, state.2.2.1))).length + 1 := by
        simp only [length_encList, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
          add_zero]
      have hnil : (encList encBits ([] : List (List Bool))).length = 0 := by
        simp only [length_encList, List.map_nil, List.sum_nil]
      have hEq1 : (encFROSTForkState ((word, (true, state.2.2.1)) :: state.1, state.2.1,
          state.2.2.1 + 1, state.2.2.2)).length =
          (encFROSTForkState ([(word, (true, state.2.2.1))] ++ state.1, [] ++ state.2.1,
            state.2.2.1 + 1, state.2.2.2)).length := rfl
      have hEq2 : (encFROSTForkState state).length =
          (encFROSTForkState (state.1, state.2.1, state.2.2.1, state.2.2.2)).length := rfl
      dsimp only
      omega

private abbrev FROSTPtsPolyInput :=
  FROSTForkStatic F × List Bool × FROSTSimBundle

private abbrev encFROSTPtsPolyInput (F : PrimeOrderGroupFamily) :
    FROSTPtsPolyInput F ↪ List Bool :=
  encProd (encFROSTForkStatic F) (encProd encBits encFROSTSimBundle)

private abbrev FROSTSigPolyInput :=
  (FROSTForkStatic F × List Bool × FROSTSimBundle) × List (List Bool)

private abbrev encFROSTSigPolyInput (F : PrimeOrderGroupFamily) :
    FROSTSigPolyInput F ↪ List Bool :=
  encProd (encFROSTPtsPolyInput F) (encList encBits)

private theorem computableInPolyTime_frostPtsPolyCommits :
    ComputableInPolyTime
      (fun q : FROSTPtsPolyInput F =>
        let req := decFROSTSignReq.decode q.2.1
        F.frostSimCommitsB q.1.1 req.1 q.1.2.2.2.2.2.2 q.1.2.2.2.2.2.1 req.2.2
          ((req.1.filter fun j => !q.1.2.2.2.2.2.2.contains j).zip q.2.2.2) (ofBits q.2.2.1))
      (encFROSTPtsPolyInput F) encFROSTCommitMap := by
  have hdec := decFROSTSignReq.computableInPolyTime
  exact F.computableInPolyTime_frostForkReqCommitsB
    (show ComputableInPolyTime (fun q : FROSTPtsPolyInput F => q.1.1)
      (encFROSTPtsPolyInput F) F.encDesc by fun_prop)
    (show ComputableInPolyTime (fun q : FROSTPtsPolyInput F => q.2.1)
      (encFROSTPtsPolyInput F) encBits by fun_prop)
    (show ComputableInPolyTime (fun q : FROSTPtsPolyInput F => q.1.2.2.2.2.2.2)
      (encFROSTPtsPolyInput F) (encList encNat) by fun_prop)
    (show ComputableInPolyTime (fun q : FROSTPtsPolyInput F => q.1.2.2.2.2.2.1)
      (encFROSTPtsPolyInput F) (encList encBits) by fun_prop)
    (show ComputableInPolyTime (fun q : FROSTPtsPolyInput F => q.2.2.1)
      (encFROSTPtsPolyInput F) encBits by fun_prop)
    (show ComputableInPolyTime (fun q : FROSTPtsPolyInput F => q.2.2.2)
      (encFROSTPtsPolyInput F) (encList (encProd encNat encNat)) by fun_prop)

private theorem frostForkSignSome_pts_poly :
    ∃ c1 d1, ∀ q : FROSTPtsPolyInput F,
      (encList encBits ((decFROSTSignReq.decode q.2.1).1.map fun i =>
        F.frostBindPayload q.1.1 q.1.2.2.2.2.1 i (decFROSTSignReq.decode q.2.1).2.1
          (F.frostSimCommitsB q.1.1 (decFROSTSignReq.decode q.2.1).1 q.1.2.2.2.2.2.2
            q.1.2.2.2.2.2.1 (decFROSTSignReq.decode q.2.1).2.2
            (((decFROSTSignReq.decode q.2.1).1.filter fun j =>
              !q.1.2.2.2.2.2.2.contains j).zip q.2.2.2) (ofBits q.2.2.1)))).length ≤
        c1 * ((encFROSTPtsPolyInput F q).length + 1) ^ d1 := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hcom := F.computableInPolyTime_frostPtsPolyCommits
  have hp : ComputableInPolyTime (fun p : FROSTPtsPolyInput F × ℕ => p.1)
      (encProd (encFROSTPtsPolyInput F) encNat) (encFROSTPtsPolyInput F) := by fun_prop
  have hptsStep : ComputableInPolyTime
      (fun q : FROSTPtsPolyInput F × ℕ =>
        let req := decFROSTSignReq.decode q.1.2.1
        let commitsB := F.frostSimCommitsB q.1.1.1 req.1 q.1.1.2.2.2.2.2.2
          q.1.1.2.2.2.2.2.1 req.2.2
          ((req.1.filter fun j => !q.1.1.2.2.2.2.2.2.contains j).zip q.1.2.2.2) (ofBits q.1.2.2.1)
        F.frostBindPayload q.1.1.1 q.1.1.2.2.2.2.1 q.2 req.2.1 commitsB)
      (encProd (encFROSTPtsPolyInput F) encNat) encBits :=
    (F.computableInPolyTime_frostBindPayload
      (show ComputableInPolyTime (fun q : FROSTPtsPolyInput F × ℕ => q.1.1.1)
        (encProd (encFROSTPtsPolyInput F) encNat) F.encDesc by fun_prop)
      (show ComputableInPolyTime (fun q : FROSTPtsPolyInput F × ℕ => q.1.1.2.2.2.2.1)
        (encProd (encFROSTPtsPolyInput F) encNat) encBits by fun_prop)
      (show ComputableInPolyTime (fun q : FROSTPtsPolyInput F × ℕ => q.2)
        (encProd (encFROSTPtsPolyInput F) encNat) encNat by fun_prop)
      (show ComputableInPolyTime
        (fun q : FROSTPtsPolyInput F × ℕ => (decFROSTSignReq.decode q.1.2.1).2.1)
        (encProd (encFROSTPtsPolyInput F) encNat) encBits by fun_prop)
      (hcom.comp hp)).of_enc_eq fun _ => rfl
  have hpts : ComputableInPolyTime
      (fun q : FROSTPtsPolyInput F => (decFROSTSignReq.decode q.2.1).1.map fun i =>
        F.frostBindPayload q.1.1 q.1.2.2.2.2.1 i (decFROSTSignReq.decode q.2.1).2.1
          (F.frostSimCommitsB q.1.1 (decFROSTSignReq.decode q.2.1).1 q.1.2.2.2.2.2.2
            q.1.2.2.2.2.2.1 (decFROSTSignReq.decode q.2.1).2.2
            (((decFROSTSignReq.decode q.2.1).1.filter fun j =>
              !q.1.2.2.2.2.2.2.contains j).zip q.2.2.2) (ofBits q.2.2.1)))
      (encFROSTPtsPolyInput F) (encList encBits) :=
    ComputableInPolyTime.mapWithInput
      (show ComputableInPolyTime (fun q : FROSTPtsPolyInput F => (decFROSTSignReq.decode q.2.1).1)
        (encFROSTPtsPolyInput F) (encList encNat) by fun_prop) hptsStep
  obtain ⟨B, hBp, hBl⟩ := hpts.polyBounded_length
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hBp
  exact ⟨c, d, fun q => (hBl q).trans (hcd _)⟩

private theorem frostForkSignSome_sig_poly
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) :
    ∃ c2 d2, ∀ p : FROSTSigPolyInput F,
      (F.frostSigPayload p.1.1.1
        (F.frostGroupCommitWord isElem p.1.1.1
          (((F.frostSimCommitsB p.1.1.1 (decFROSTSignReq.decode p.1.2.1).1 p.1.1.2.2.2.2.2.2
            p.1.1.2.2.2.2.2.1 (decFROSTSignReq.decode p.1.2.1).2.2
            (((decFROSTSignReq.decode p.1.2.1).1.filter fun j =>
              !p.1.1.2.2.2.2.2.2.contains j).zip p.1.2.2.2)
            (ofBits p.1.2.2.1)).map Prod.snd).zip (p.2.map ofBits)))
        p.1.1.2.2.2.2.1 (decFROSTSignReq.decode p.1.2.1).2.1).length ≤
        c2 * ((encFROSTSigPolyInput F p).length + 1) ^ d2 := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hd : ComputableInPolyTime (fun p : FROSTSigPolyInput F => p.1.1.1)
      (encFROSTSigPolyInput F) F.encDesc := by fun_prop
  have hcom := F.computableInPolyTime_frostPtsPolyCommits.comp
    (show ComputableInPolyTime (fun p : FROSTSigPolyInput F => p.1)
      (encFROSTSigPolyInput F) (encFROSTPtsPolyInput F) by fun_prop)
  have hcsnd : ComputableInPolyTime
      (fun p : FROSTSigPolyInput F =>
        (let req := decFROSTSignReq.decode p.1.2.1
        F.frostSimCommitsB p.1.1.1 req.1 p.1.1.2.2.2.2.2.2 p.1.1.2.2.2.2.2.1 req.2.2
          ((req.1.filter fun j => !p.1.1.2.2.2.2.2.2.contains j).zip p.1.2.2.2)
          (ofBits p.1.2.2.1)).map Prod.snd)
      (encFROSTSigPolyInput F) (encList encFROSTCommitWord) :=
    ComputableInPolyTime.mapWithInput hcom
      (show ComputableInPolyTime (fun q : FROSTSigPolyInput F × (ℕ × FROSTCommitWord) => q.2.2)
        (encProd (encFROSTSigPolyInput F) (encProd encNat encFROSTCommitWord))
        encFROSTCommitWord by fun_prop)
  have hrho : ComputableInPolyTime (fun p : FROSTSigPolyInput F => p.2.map ofBits)
      (encFROSTSigPolyInput F) (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (show ComputableInPolyTime (fun p : FROSTSigPolyInput F => p.2)
        (encFROSTSigPolyInput F) (encList encBits) by fun_prop)
      (ComputableInPolyTime.bitsToNat.comp (by fun_prop))
  have hR := F.computableInPolyTime_frostGroupCommitWord hisElem hmem hd
    ((ComputableInPolyTime.zip encFROSTCommitWord encNat).comp (hcsnd.prod hrho))
  have hsig := F.computableInPolyTime_frostSigPayload hd hR
    (show ComputableInPolyTime (fun p : FROSTSigPolyInput F => p.1.1.2.2.2.2.1)
      (encFROSTSigPolyInput F) encBits by fun_prop)
    (show ComputableInPolyTime (fun p : FROSTSigPolyInput F => (decFROSTSignReq.decode p.1.2.1).2.1)
      (encFROSTSigPolyInput F) encBits by fun_prop)
  obtain ⟨B, hBp, hBl⟩ := hsig.polyBounded_length
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hBp
  exact ⟨c, d, fun p => by
    simpa only [encBits_apply, Function.comp_apply] using (hBl p).trans (hcd _)⟩

private theorem frostForkSignCore_add_entries_bound {N c0 d0 c1 d1 c2 d2 : ℕ}
    {req : FROSTSignReq} {banks : FROSTForkBanks} {bindRes : FROSTBindAcc}
    {d : F.Desc} {pk : List Bool} {commitsB : List (ℕ × FROSTCommitWord)} {sigPt : List Bool}
    (hBanksN : (encFROSTForkBanks banks).length ≤ N)
    (hqLen : req.1.length ≤ c0 * (N + 1) ^ d0)
    (hptsB : (encList encBits (req.1.map fun i => F.frostBindPayload d pk i req.2.1
        commitsB)).length ≤ c1 * 7 ^ d1 * (N + 1) ^ d1)
    (hsigB : sigPt.length ≤ c2 * (20 + 2 * c0) ^ d2 * (N + 1) ^ ((d0 + 1) * d2))
    (hbi : bindRes.2.1.length ≤ req.1.length ∧
      ∀ e ∈ bindRes.2.1, e.2.1 = true ∧ e.2.2 < banks.1.length ∧
        ∃ i ∈ req.1, e.1 = F.frostBindPayload d pk i req.2.1 commitsB)
    {roCache : List FROSTForkEntry} {simIdx : ℕ} (hsim : simIdx ≤ banks.2.length) :
    let roCache' := bindRes.2.1 ++ roCache
    let roCache'' := if (roCache'.lookup sigPt).isSome then roCache'
      else (sigPt, (false, simIdx)) :: roCache'
    ∃ extra : List FROSTForkEntry,
      roCache'' = extra ++ roCache ∧
      (encList encFROSTForkEntry extra).length ≤
        (c0 * (N + 1) ^ d0) * (2 * (2 * (c1 * 7 ^ d1 * (N + 1) ^ d1) + 1 + (3 + N)) + 1) +
          (2 * (2 * (c2 * (20 + 2 * c0) ^ d2 * (N + 1) ^ ((d0 + 1) * d2)) + 1 + (3 + N)) + 1) := by
  have hBindE : (encList encFROSTForkEntry bindRes.2.1).length ≤
      c0 * (N + 1) ^ d0 * (2 * (2 * (c1 * 7 ^ d1 * (N + 1) ^ d1) + 1 + (3 + N)) + 1) := by
    rw [length_encList]
    refine le_trans (Cslib.Tactic.CircuitBound.sum_map_le_length_mul
      (B := 2 * (2 * (c1 * 7 ^ d1 * (N + 1) ^ d1) + 1 + (3 + N)) + 1) fun e he => ?_)
      (Nat.mul_le_mul_right _ (hbi.1.trans hqLen))
    rcases hbi.2 e he with ⟨_, hidx, i, hi, heq⟩
    have hpt : e.1.length ≤ c1 * 7 ^ d1 * (N + 1) ^ d1 := by
      have hmem : e.1 ∈ req.1.map fun j => F.frostBindPayload d pk j req.2.1 commitsB :=
        heq ▸ List.mem_map_of_mem hi
      exact (length_le_encList_of_mem encBits hmem |>.trans (by simp [encBits_apply])).trans hptsB
    have hidxN : e.2.2 ≤ N := le_trans hidx.le (le_trans (length_le_length_encList encBits _)
      (by dsimp only [encFROSTForkBanks] at hBanksN; rw [length_encProd] at hBanksN; omega))
    have hb1 : (encBool e.2.1).length ≤ 1 := by simp [encBool]
    dsimp only [encFROSTForkEntry]; rw [length_encProd, length_encProd]
    simp only [encBits_apply, encUnary_apply, List.length_replicate]; omega
  dsimp only
  split_ifs
  · exact ⟨bindRes.2.1, rfl, hBindE.trans (Nat.le_add_right _ _)⟩
  · refine ⟨(sigPt, (false, simIdx)) :: bindRes.2.1, rfl, ?_⟩
    have hsimN : simIdx ≤ N :=
      le_trans hsim (le_trans (length_le_length_encList encFROSTSimBundle _)
        (by dsimp only [encFROSTForkBanks] at hBanksN; rw [length_encProd] at hBanksN; omega))
    have hb1 : (encBool false).length ≤ 1 := by simp [encBool]
    have hE : (encFROSTForkEntry (sigPt, (false, simIdx))).length ≤
        2 * (c2 * (20 + 2 * c0) ^ d2 * (N + 1) ^ ((d0 + 1) * d2)) + 1 + (3 + N) := by
      dsimp only [encFROSTForkEntry]; rw [length_encProd, length_encProd]
      simp only [encBits_apply, encUnary_apply, List.length_replicate]; omega
    rw [length_encList, List.map_cons, List.sum_cons, ← length_encList]
    omega

private theorem frostForkSignSome_arith_left {N c0 d0 c1 d1 c2 d2 : ℕ} :
    let P := N + 1
    let D := (d0 + 2) * (d2 + 1) + d1 + 4
    let M := (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) * P ^ D
    c0 * P ^ d0 * (2 * (2 * (c1 * 7 ^ d1 * P ^ d1) + 1 + (3 + N)) + 1) ≤ 13 * M := by
  intro P D M
  have hPpos : 1 ≤ P := Nat.succ_pos N
  set X := (c1 + 1) * 8 ^ (d1 + 1) * P ^ (d1 + 1)
  have hX1 : c1 * 7 ^ d1 * P ^ d1 ≤ X := by
    have h7 : 7 ^ d1 ≤ 8 ^ (d1 + 1) :=
      (Nat.pow_le_pow_left (by omega : 7 ≤ 8) d1).trans (Nat.pow_le_pow_right (by omega)
        (Nat.le_succ d1))
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ c1) h7)
      (Nat.pow_le_pow_right hPpos (Nat.le_succ d1))
  have hX2 : P ≤ X := by
    have h1 : 1 ≤ (c1 + 1) * 8 ^ (d1 + 1) :=
      Nat.mul_pos (Nat.succ_pos c1) (Nat.pow_pos (by omega))
    calc P = 1 * P ^ 1 := by simp
      _ ≤ (c1 + 1) * 8 ^ (d1 + 1) * P ^ (d1 + 1) :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_right hPpos (Nat.le_add_left 1 d1))
  have hA1 : 2 * (2 * (c1 * 7 ^ d1 * P ^ d1) + 1 + (3 + N)) + 1 ≤ 13 * X := by
    have hP3 : 3 + N = P + 2 := by omega
    have h1_le_P : 1 ≤ P := hPpos
    omega
  have hXM : (c0 + 1) * P ^ d0 * X ≤ M := by
    have hpow : P ^ d0 * P ^ (d1 + 1) ≤ P ^ D := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hPpos (by dsimp only [D]; nlinarith)
    have h20 : 1 ≤ (c2 + 1) * (20 + 2 * c0) ^ (d2 + 1) :=
      Nat.mul_pos (Nat.succ_pos c2) (Nat.pow_pos (by omega))
    calc (c0 + 1) * P ^ d0 * X
        = ((c0 + 1) * (c1 + 1) * 8 ^ (d1 + 1)) * (1 * (P ^ d0 * P ^ (d1 + 1))) := by ring
      _ ≤ ((c0 + 1) * (c1 + 1) * 8 ^ (d1 + 1)) *
            (((c2 + 1) * (20 + 2 * c0) ^ (d2 + 1)) * P ^ D) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h20 hpow)
      _ = M := by dsimp only [M]; ring
  calc c0 * P ^ d0 * (2 * (2 * (c1 * 7 ^ d1 * P ^ d1) + 1 + (3 + N)) + 1)
      ≤ (c0 + 1) * P ^ d0 * (13 * X) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ c0)) hA1
    _ = 13 * ((c0 + 1) * P ^ d0 * X) := by ring
    _ ≤ 13 * M := Nat.mul_le_mul_left 13 hXM

private theorem frostForkSignSome_arith_right {N c0 d0 c1 d1 c2 d2 : ℕ} :
    let P := N + 1
    let D := (d0 + 2) * (d2 + 1) + d1 + 4
    let M := (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) * P ^ D
    2 * (2 * (c2 * (20 + 2 * c0) ^ d2 * P ^ ((d0 + 1) * d2)) + 1 + (3 + N)) + 1 ≤ 13 * M := by
  intro P D M
  have hPpos : 1 ≤ P := Nat.succ_pos N
  have hpowD : ∀ k ≤ D, P ^ k ≤ P ^ D := fun _ hk => Nat.pow_le_pow_right hPpos hk
  have hD2 : (d0 + 1) * d2 + 1 ≤ D := by dsimp only [D]; nlinarith
  have hc2 : c2 * (20 + 2 * c0) ^ d2 * P ^ ((d0 + 1) * d2) ≤ M := by
    have h1 : 1 ≤ (c0 + 1) * (c1 + 1) := Nat.mul_pos (Nat.succ_pos c0) (Nat.succ_pos c1)
    have h8 : 1 ≤ 8 ^ (d1 + 1) := Nat.pow_pos (by omega)
    have h20 : (20 + 2 * c0) ^ d2 ≤ (20 + 2 * c0) ^ (d2 + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ d2)
    have hpre : c2 * (20 + 2 * c0) ^ d2 ≤
        (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) := by
      calc c2 * (20 + 2 * c0) ^ d2 = 1 * (c2 * 1 * (20 + 2 * c0) ^ d2) := by ring
        _ ≤ ((c0 + 1) * (c1 + 1)) * ((c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ c2) h8) h20)
        _ = (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) := by ring
    exact Nat.mul_le_mul hpre (hpowD _ (by omega))
  have hP_M : P ≤ M := by
    have hpre : 1 ≤ (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos c0) (Nat.succ_pos c1))
        (Nat.succ_pos c2)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    calc P = 1 * P ^ 1 := by simp
      _ ≤ M := Nat.mul_le_mul hpre (hpowD 1 (by omega))
  omega

private theorem frostForkSignSome_arith {N c0 d0 c1 d1 c2 d2 eLen mLen : ℕ}
    (hmLen : mLen ≤ 2 * (c0 * (N + 1) ^ d0) + 1)
    (hexEnc : eLen ≤ c0 * (N + 1) ^ d0 *
        (2 * (2 * (c1 * 7 ^ d1 * (N + 1) ^ d1) + 1 + (3 + N)) + 1) +
        (2 * (2 * (c2 * (20 + 2 * c0) ^ d2 * (N + 1) ^ ((d0 + 1) * d2)) + 1 + (3 + N)) + 1)) :
    2 * eLen + 2 * mLen + 2 * N + 3 ≤
      (100 * (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) + 100) *
        (N + 1) ^ ((d0 + 2) * (d2 + 1) + d1 + 4) := by
  set P := N + 1
  set D := (d0 + 2) * (d2 + 1) + d1 + 4
  set M := (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) * P ^ D
  have hPpos : 1 ≤ P := Nat.succ_pos N
  have hpre : 1 ≤ (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos c0) (Nat.succ_pos c1))
      (Nat.succ_pos c2)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hpowD : ∀ k ≤ D, P ^ k ≤ P ^ D := fun _ hk => Nat.pow_le_pow_right hPpos hk
  have hA := frostForkSignSome_arith_left (N := N) (c0 := c0) (d0 := d0) (c1 := c1) (d1 := d1)
    (c2 := c2) (d2 := d2)
  have hB := frostForkSignSome_arith_right (N := N) (c0 := c0) (d0 := d0) (c1 := c1) (d1 := d1)
    (c2 := c2) (d2 := d2)
  have hc0M : c0 * P ^ d0 ≤ M := by
    have h1 : 1 ≤ (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos c1) (Nat.succ_pos c2))
        (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    calc c0 * P ^ d0 ≤ (c0 + 1) * 1 * P ^ D :=
        Nat.mul_le_mul (by omega) (hpowD d0 (by dsimp only [D]; nlinarith))
      _ ≤ (c0 + 1) * ((c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1)) * P ^ D :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      _ = M := by dsimp only [M]; ring
  have hP_M : P ≤ M := by
    calc P = 1 * P ^ 1 := by simp
      _ ≤ M := Nat.mul_le_mul hpre (hpowD 1 (by omega))
  have he : eLen ≤ 13 * M + 13 * M := hexEnc.trans (add_le_add hA hB)
  have hm : mLen ≤ 2 * M + 1 :=
    hmLen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc0M) 1)
  have hN : N ≤ M := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hP_M)
  have h1M : 1 ≤ M := hPpos.trans hP_M
  have hfin : 2 * eLen + 2 * mLen + 2 * N + 3 ≤ 100 * M := by omega
  calc 2 * eLen + 2 * mLen + 2 * N + 3 ≤ 100 * M := hfin
    _ ≤ (100 * (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) + 100) *
          P ^ D := by
        rw [Nat.add_mul]
        exact le_trans (le_of_eq (by dsimp only [M]; ring)) (Nat.le_add_right _ _)

private theorem frostForkSignSome_caller_len_bounds {F : PrimeOrderGroupFamily}
    (caller : FROSTForkCaller F) (reqWord : List Bool) :
    let N := (encProd (encFROSTForkCaller F) encBits (caller, reqWord)).length
    (encFROSTForkStatic F caller.2.1).length ≤ N ∧
      (encFROSTForkBanks caller.2.2).length ≤ N ∧ reqWord.length ≤ N := by
  intro N
  have hCallerN : (encFROSTForkCaller F caller).length ≤ N := by
    dsimp only [N]
    (conv_rhs => rw [length_encProd])
    dsimp only
    omega
  have hPairN : (encProd (encFROSTForkStatic F) encFROSTForkBanks caller.2).length ≤ N := by
    dsimp only [encFROSTForkCaller] at hCallerN
    (conv_lhs at hCallerN => rw [length_encProd])
    omega
  have hStaticN : (encFROSTForkStatic F caller.2.1).length ≤ N := by
    (conv_lhs at hPairN => rw [length_encProd])
    omega
  have hBanksN : (encFROSTForkBanks caller.2.2).length ≤ N := by
    (conv_lhs at hPairN => rw [length_encProd])
    omega
  have hReqN : reqWord.length ≤ N := by
    dsimp only [N]
    (conv_rhs => rw [length_encProd])
    dsimp only
    simp only [encBits_apply]
    omega
  exact ⟨hStaticN, hBanksN, hReqN⟩

private theorem frostForkSignSome_sig_bound {c0 d0 c1 d1 c2 d2 : ℕ}
    (h1 : ∀ q : FROSTPtsPolyInput F,
      (encList encBits ((decFROSTSignReq.decode q.2.1).1.map fun i =>
        F.frostBindPayload q.1.1 q.1.2.2.2.2.1 i (decFROSTSignReq.decode q.2.1).2.1
          (F.frostSimCommitsB q.1.1 (decFROSTSignReq.decode q.2.1).1 q.1.2.2.2.2.2.2
            q.1.2.2.2.2.2.1 (decFROSTSignReq.decode q.2.1).2.2
            (((decFROSTSignReq.decode q.2.1).1.filter fun j =>
              !q.1.2.2.2.2.2.2.contains j).zip q.2.2.2) (ofBits q.2.2.1)))).length ≤
        c1 * ((encFROSTPtsPolyInput F q).length + 1) ^ d1)
    {isElem : F.Desc × List Bool → Bool}
    (h2 : ∀ p : FROSTSigPolyInput F,
      (F.frostSigPayload p.1.1.1
        (F.frostGroupCommitWord isElem p.1.1.1
          (((F.frostSimCommitsB p.1.1.1 (decFROSTSignReq.decode p.1.2.1).1 p.1.1.2.2.2.2.2.2
            p.1.1.2.2.2.2.2.1 (decFROSTSignReq.decode p.1.2.1).2.2
            (((decFROSTSignReq.decode p.1.2.1).1.filter fun j =>
              !p.1.1.2.2.2.2.2.2.contains j).zip p.1.2.2.2)
            (ofBits p.1.2.2.1)).map Prod.snd).zip (p.2.map ofBits)))
        p.1.1.2.2.2.2.1 (decFROSTSignReq.decode p.1.2.1).2.1).length ≤
        c2 * ((encFROSTSigPolyInput F p).length + 1) ^ d2)
    {static : FROSTForkStatic F} {reqWord : List Bool}
    {bundle : FROSTSimBundle} {N : ℕ} {rhoBits : List (List Bool)}
    (hStaticN : (encFROSTForkStatic F static).length ≤ N) (hReqN : reqWord.length ≤ N)
    (hbundle : (encFROSTSimBundle bundle).length ≤ N)
    (hrhoLen : (encList encBits rhoBits).length ≤ c0 * (N + 1) ^ d0 * (2 * N + 1)) :
    (encList encBits ((decFROSTSignReq.decode reqWord).1.map fun i =>
      F.frostBindPayload static.1 static.2.2.2.2.1 i (decFROSTSignReq.decode reqWord).2.1
        (F.frostSimCommitsB static.1 (decFROSTSignReq.decode reqWord).1 static.2.2.2.2.2.2
          static.2.2.2.2.2.1 (decFROSTSignReq.decode reqWord).2.2
          (((decFROSTSignReq.decode reqWord).1.filter fun j =>
            !static.2.2.2.2.2.2.contains j).zip bundle.2) (ofBits bundle.1)))).length ≤
        c1 * 7 ^ d1 * (N + 1) ^ d1 ∧
      (F.frostSigPayload static.1
        (F.frostGroupCommitWord isElem static.1
          (((F.frostSimCommitsB static.1 (decFROSTSignReq.decode reqWord).1 static.2.2.2.2.2.2
            static.2.2.2.2.2.1 (decFROSTSignReq.decode reqWord).2.2
            (((decFROSTSignReq.decode reqWord).1.filter fun j =>
              !static.2.2.2.2.2.2.contains j).zip bundle.2)
            (ofBits bundle.1)).map Prod.snd).zip (rhoBits.map ofBits)))
        static.2.2.2.2.1 (decFROSTSignReq.decode reqWord).2.1).length ≤
        c2 * (20 + 2 * c0) ^ d2 * (N + 1) ^ ((d0 + 1) * d2) := by
  have hright :
      (encProd encBits encFROSTSimBundle (reqWord, bundle)).length ≤ 2 * N + 1 + N := by
    conv_lhs => rw [length_encProd]
    simp only [encBits_apply]
    omega
  have hqIn : (encFROSTPtsPolyInput F (static, reqWord, bundle)).length ≤ 6 * N + 6 := by
    dsimp only [encFROSTPtsPolyInput]
    rw [length_encProd]
    dsimp only
    omega
  have hptsB := (h1 (static, reqWord, bundle)).trans (by
    calc c1 * ((encFROSTPtsPolyInput F (static, reqWord, bundle)).length + 1) ^ d1 ≤
        c1 * (7 * (N + 1)) ^ d1 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d1)
      _ = c1 * 7 ^ d1 * (N + 1) ^ d1 := by rw [Nat.mul_pow, Nat.mul_assoc])
  have hsigIn : (encFROSTSigPolyInput F ((static, reqWord, bundle), rhoBits)).length + 1 ≤
      (15 + 2 * c0) * (N + 1) ^ (d0 + 1) := by
    dsimp only [encFROSTSigPolyInput]; conv_lhs => rw [length_encProd]; dsimp only
    set B := (N + 1) ^ d0 * (N + 1)
    have h1pow : 6 * N + 7 ≤ 7 * B := by
      have := Nat.le_self_pow (Nat.succ_ne_zero d0) (N + 1); rw [Nat.pow_succ] at this; omega
    have h2n : 2 * N + 1 ≤ 2 * (N + 1) := by omega
    have hmul : c0 * (N + 1) ^ d0 * (2 * N + 1) ≤ 2 * c0 * B :=
      (Nat.mul_le_mul_left (c0 * (N + 1) ^ d0) h2n).trans_eq (by dsimp only [B]; ring)
    have hd_eq : (15 + 2 * c0) * B = 15 * B + 2 * c0 * B := by ring
    rw [Nat.pow_succ]; dsimp only [B] at hd_eq hmul h1pow ⊢; omega
  have hsigB := (h2 ((static, reqWord, bundle), rhoBits)).trans (by
    calc c2 * ((encFROSTSigPolyInput F ((static, reqWord, bundle), rhoBits)).length + 1) ^ d2 ≤
        c2 * ((15 + 2 * c0) * (N + 1) ^ (d0 + 1)) ^ d2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsigIn d2)
      _ ≤ c2 * (20 + 2 * c0) ^ d2 * (N + 1) ^ ((d0 + 1) * d2) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left (by omega) d2)))
  exact ⟨hptsB, hsigB⟩

private theorem frostForkSign_req_bounds {req : FROSTSignReq} {B : ℕ}
    (hdecB : (encFROSTSignReq req).length ≤ B) :
    req.1.length ≤ B ∧ (encList encBits [req.2.1]).length ≤ 2 * B + 1 := by
  have hqLen : req.1.length ≤ B := by
    have hlen := length_le_length_encList encNat req.1
    dsimp only [encFROSTSignReq] at hdecB
    (conv_lhs at hdecB => rw [length_encProd])
    omega
  have hmsgLen : req.2.1.length ≤ B := by
    dsimp only [encFROSTSignReq] at hdecB
    (conv_lhs at hdecB => rw [length_encProd, length_encProd])
    simp only [encBits_apply] at hdecB
    omega
  have hmLen : (encList encBits [req.2.1]).length ≤ 2 * B + 1 := by
    simp only [length_encList, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      encBits_apply, add_zero]
    omega
  exact ⟨hqLen, hmLen⟩

private theorem frostForkSign_rhoLen_bound {ws : List (List Bool)} {B N : ℕ}
    (hlen : ws.length ≤ B) (hw : ∀ w ∈ ws, w.length ≤ N) :
    (encList encBits ws).length ≤ B * (2 * N + 1) := by
  rw [length_encList]
  have hm : (ws.map fun a => 2 * (encBits a).length + 1).sum ≤ ws.length * (2 * N + 1) :=
    Cslib.Tactic.CircuitBound.sum_map_le_length_mul fun w hwMem =>
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hw w hwMem)) 1
  exact hm.trans (Nat.mul_le_mul_right _ hlen)

private theorem frostForkSignSome_growth_bound
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) :
    ∃ (cS dS : ℕ),
      ∀ (caller : FROSTForkCaller F) (reqWord : List Bool) (state : FROSTForkState),
        FROSTForkInvariant caller.2.2 state →
        FROSTForkInvariant caller.2.2
            (F.frostForkStep isElem caller.2.1 caller.2.2 (false, reqWord) state).2 ∧
        (encFROSTForkState
            (F.frostForkStep isElem caller.2.1 caller.2.2 (false, reqWord) state).2).length ≤
          (encFROSTForkState state).length +
            cS * ((encProd (encFROSTForkCaller F) encBits (caller, reqWord)).length + 1) ^ dS := by
  obtain ⟨B0, hB0, h0l⟩ := decFROSTSignReq.computableInPolyTime.polyBounded_length
  obtain ⟨c0, d0, h0⟩ := polynomiallyBounded_iff_le.mp hB0
  obtain ⟨c1, d1, h1⟩ := F.frostForkSignSome_pts_poly
  obtain ⟨c2, d2, h2⟩ := F.frostForkSignSome_sig_poly hisElem hmem
  let dA := (d0 + 2) * (d2 + 1) + d1 + 4
  let cA := 100 * (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) + 100
  refine ⟨cA, dA, fun ⟨tape, static, banks⟩ reqWord state ⟨hs1, hs2⟩ => ?_⟩
  rcases static with ⟨d, parties, threshold, width, pk, vks, corrupt⟩
  dsimp only at hs1 hs2
  obtain ⟨hStaticN, hBanksN, hReqN⟩ := frostForkSignSome_caller_len_bounds
    (tape, (d, parties, threshold, width, pk, vks, corrupt), banks) reqWord
  set N := (encProd (encFROSTForkCaller F) encBits
    ((tape, (d, parties, threshold, width, pk, vks, corrupt), banks), reqWord)).length
  simp only [frostForkStep, Bool.false_eq_true, ite_false, frostForkSignCore]
  split_ifs with hval
  · cases hg : banks.2[state.2.2.2]? with
    | none => exact ⟨⟨hs1, hs2⟩, Nat.le_add_right _ _⟩
    | some bundle =>
      set req := decFROSTSignReq.decode reqWord
      set commitsB := F.frostSimCommitsB d req.1 corrupt vks req.2.2
        ((req.1.filter fun i => !corrupt.contains i).zip bundle.2) (ofBits bundle.1)
      set bindRes := F.frostBindFold d pk req.2.1 commitsB banks state.1 state.2.2.1 req.1
      have hbi := F.frostBindFold_inv d pk req.2.1 commitsB banks state.1 req.1 hs1
      have hsim : state.2.2.2 < banks.2.length := (List.getElem?_eq_some_iff.mp hg).1
      refine ⟨⟨by dsimp only; exact hbi.2.2.1, hsim⟩, ?_⟩
      have hbundle : (encFROSTSimBundle bundle).length ≤ N := by
        have hm := length_le_encList_of_mem encFROSTSimBundle (List.mem_of_getElem? hg)
        dsimp only [encFROSTForkBanks] at hBanksN; rw [length_encProd] at hBanksN; omega
      have hdecB : (encFROSTSignReq req).length ≤ c0 * (N + 1) ^ d0 :=
        (h0l reqWord).trans ((h0 reqWord.length).trans
          (Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (Nat.add_le_add_right hReqN 1) d0)))
      obtain ⟨hqLen, hmLen⟩ := frostForkSign_req_bounds hdecB
      have hrhoLen : (encList encBits bindRes.1).length ≤ c0 * (N + 1) ^ d0 * (2 * N + 1) :=
        frostForkSign_rhoLen_bound (hbi.1.trans hqLen) fun w hw =>
          (hbi.2.2.2.1 w hw).trans hBanksN
      obtain ⟨hptsB, hsigB⟩ := F.frostForkSignSome_sig_bound h1 h2 hStaticN hReqN hbundle hrhoLen
      rcases F.frostForkSignCore_add_entries_bound hBanksN hqLen hptsB hsigB
        ⟨hbi.2.1, hbi.2.2.2.2⟩ hsim.le (roCache := state.1) with ⟨extra, hroEq, hexEnc⟩
      have hnextN : bindRes.2.2 ≤ state.2.2.1 + N := by
        have h1b : banks.1.length ≤ N := by
          refine le_trans (length_le_length_encList encBits _) ?_
          dsimp only [encFROSTForkBanks] at hBanksN
          (conv_lhs at hBanksN => rw [length_encProd])
          omega
        exact hbi.2.2.1.trans (h1b.trans (Nat.le_add_left _ _))
      have hlenSt := length_frostForkState_add extra [req.2.1] state.1 state.2.1
        state.2.2.1 state.2.2.2 bindRes.2.2 (state.2.2.2 + 1) N hnextN (by omega)
      dsimp only at hroEq ⊢
      rw [hroEq, show req.2.1 :: state.2.1 = [req.2.1] ++ state.2.1 from rfl]
      exact hlenSt.trans (Nat.add_le_add_left (frostForkSignSome_arith hmLen hexEnc) _)
  · exact ⟨⟨hs1, hs2⟩, Nat.le_add_right _ _⟩

private noncomputable def frostForkRun (isElem : F.Desc × List Bool → Bool)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg : ℕ) (caller : FROSTForkCaller F) :
    ProbComp (List Bool × FROSTForkState) :=
  let inp := (encProd encUnary encBits) (caller.1.1, caller.1.2.1)
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (fun req state => pure (F.frostForkStep isElem caller.2.1 caller.2.2 req state)))
    (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
      (List.take (c * (inp.length + 1) ^ deg) caller.1.2.2) inp)).run
    ([], [], 0, 0)

private theorem computableInPolyTime_frostForkPrep (c deg : ℕ) :
    ComputableInPolyTime
      (fun caller : FROSTForkCaller F =>
        let inp := (encProd encUnary encBits) (caller.1.1, caller.1.2.1)
        (List.take (c * (inp.length + 1) ^ deg) caller.1.2.2, inp))
      (encFROSTForkCaller F) (encProd encBits encBits) := by
  have hinp : ComputableInPolyTime
      (fun caller : FROSTForkCaller F => (encProd encUnary encBits) (caller.1.1, caller.1.2.1))
      (encFROSTForkCaller F) encBits :=
    ComputableInPolyTime.encoding_comp (show ComputableInPolyTime
      (fun caller : FROSTForkCaller F => (caller.1.1, caller.1.2.1))
      (encFROSTForkCaller F) (encProd encUnary encBits) by fun_prop)
  have hlen : ComputableInPolyTime
      (fun caller : FROSTForkCaller F =>
        c * (((encProd encUnary encBits) (caller.1.1, caller.1.2.1)).length + 1) ^ deg)
      (encFROSTForkCaller F) encUnary := by
    have hbl := ComputableInPolyTime.length_bits.comp hinp
    fun_prop
  have htake := ComputableInPolyTime.bitsTake.comp
    ((show ComputableInPolyTime (fun caller : FROSTForkCaller F => caller.1.2.2)
      (encFROSTForkCaller F) encBits by fun_prop).prod hlen)
  exact htake.prod hinp

private theorem isPPTOn_frostForkRun
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg : ℕ)
    (hmachine : IsOraclePPTOn (encProd encBits encBits) encBits fun p =>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2) :
    IsPPTOn (encFROSTForkCaller F) (encProd encBits encFROSTForkState)
      (F.frostForkRun isElem machine c deg) := by
  have hhandler : IsPPTOn
      (encHandlerCall (encFROSTForkCaller F) encBool encFROSTForkState)
      (encProd encBits encFROSTForkState)
      (fun x : FROSTForkCaller F × (Bool × List Bool) × FROSTForkState =>
        (pure (F.frostForkStep isElem x.1.2.1 x.1.2.2 x.2.1 x.2.2) :
          ProbComp (List Bool × FROSTForkState))) :=
    ((F.computableInPolyTime_frostForkStep hisElem hmem).comp
      (show ComputableInPolyTime
        (fun x : FROSTForkCaller F × (Bool × List Bool) × FROSTForkState =>
          (x.1.2.1, x.1.2.2, x.2.1, x.2.2))
        (encHandlerCall (encFROSTForkCaller F) encBool encFROSTForkState)
        (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
          (encProd (encProd encBool encBits) encFROSTForkState))) by fun_prop)).isPPTOn
  obtain ⟨cS, dS, hS⟩ := F.frostForkSignSome_growth_bound hisElem hmem
  let cG := 100 + cS
  let dG := max 1 dS
  refine hmachine.run_interpret_preprocess_of_bounded_growth
    (F.computableInPolyTime_frostForkPrep c deg) hhandler (ComputableInPolyTime.const _)
    (fun caller state => FROSTForkInvariant caller.2.2 state)
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (growth := fun caller w =>
      cG * ((encProd (encFROSTForkCaller F) encBits (caller, w)).length + 1) ^ dG)
    ⟨fun m => cG * (m + 1) ^ dG, by fun_prop, fun _ => le_rfl⟩ ?_
  intro caller req state hinv res hres
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
  subst hres
  rcases req with ⟨b, w⟩
  set N := (encProd (encFROSTForkCaller F) encBits (caller, w)).length
  cases b with
  | true =>
    rcases F.frostForkStep_ro_growth caller w state isElem hinv with ⟨h1, h2⟩
    refine ⟨h1, h2.trans (Nat.add_le_add_left ?_ _)⟩
    have h1n : N + 1 ≤ (N + 1) ^ dG := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ N + 1) (le_max_left 1 dS)
    exact Nat.mul_le_mul (Nat.le_add_right 100 cS) h1n
  | false =>
    rcases hS caller w state hinv with ⟨h1, h2⟩
    refine ⟨h1, h2.trans (Nat.add_le_add_left ?_ _)⟩
    exact Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.pow_le_pow_right (by omega : 1 ≤ N + 1) (le_max_right 1 dS))

private def frostForkFinal (d : F.Desc) (pk : List Bool) (banks : FROSTForkBanks)
    (out : List Bool × FROSTForkState) : ℕ × List Bool × List Bool :=
  let resWord := (Decoder.bits.pair Decoder.bits).decode out.1
  let msg := resWord.1
  let tz := (Decoder.bits.pair Decoder.bits).decode resWord.2
  let state := out.2
  if state.2.1.contains msg then (0, [], [])
  else
    let sigPt := F.frostSigPayload d tz.1 pk msg
    let ch : ℕ × List Bool :=
      (state.1.lookup sigPt).elim
        (state.2.2.1, banks.1.getD state.2.2.1 [])
        fun tag => if tag.1 then (tag.2, frostROLookupWord banks tag.1 tag.2)
          else (banks.1.length, [])
    if ch.1 < banks.1.length && F.encodeSchnorrVerify d pk tz.1 ch.2 tz.2 then
      (ch.1 + 1, ch.2, tz.2)
    else (0, [], [])

private abbrev FROSTForkFinalInput :=
  (F.Desc × List Bool × FROSTForkBanks) × (List Bool × FROSTForkState)

private abbrev encFROSTForkFinalInput (F : PrimeOrderGroupFamily) :
    FROSTForkFinalInput F ↪ List Bool :=
  encProd (encProd F.encDesc (encProd encBits encFROSTForkBanks))
    (encProd encBits encFROSTForkState)

private theorem computableInPolyTime_frostForkFinalCh :
    ComputableInPolyTime
      (fun x : FROSTForkFinalInput F =>
        let resWord := (Decoder.bits.pair Decoder.bits).decode x.2.1
        let tz := (Decoder.bits.pair Decoder.bits).decode resWord.2
        (x.2.2.1.lookup (F.frostSigPayload x.1.1 tz.1 x.1.2.1 resWord.1)).elim
          (x.2.2.2.2.1, x.1.2.2.1.getD x.2.2.2.2.1 [])
          fun tag => if tag.1 then (tag.2, frostROLookupWord x.1.2.2 tag.1 tag.2)
            else (x.1.2.2.1.length, []))
      (encFROSTForkFinalInput F) (encProd encUnary encBits) := by
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hmsg : ComputableInPolyTime
      (fun x : FROSTForkFinalInput F => ((Decoder.bits.pair Decoder.bits).decode x.2.1).1)
      (encFROSTForkFinalInput F) encBits := by fun_prop
  have htz1 : ComputableInPolyTime
      (fun x : FROSTForkFinalInput F =>
        ((Decoder.bits.pair Decoder.bits).decode
          ((Decoder.bits.pair Decoder.bits).decode x.2.1).2).1)
      (encFROSTForkFinalInput F) encBits := by fun_prop
  have hsigPt := F.computableInPolyTime_frostSigPayload
    (show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.1.1)
      (encFROSTForkFinalInput F) F.encDesc by fun_prop)
    htz1
    (show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.1.2.1)
      (encFROSTForkFinalInput F) encBits by fun_prop)
    hmsg
  have hlook := ComputableInPolyTime.listLookup_with
    (show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.2.2.1)
      (encFROSTForkFinalInput F) (encList encFROSTForkEntry) by fun_prop) hsigPt
  have hnone := (show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.2.2.2.2.1)
      (encFROSTForkFinalInput F) encUnary by fun_prop).prod
    (ComputableInPolyTime.listGetDWithInput
      (show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.1.2.2.1)
        (encFROSTForkFinalInput F) (encList encBits) by fun_prop)
      (show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.2.2.2.2.1)
        (encFROSTForkFinalInput F) encUnary by fun_prop) [])
  have htag := ComputableInPolyTime.ite'
    (show ComputableInPolyTime (fun q : FROSTForkFinalInput F × (Bool × ℕ) => q.2.1)
      (encProd (encFROSTForkFinalInput F) (encProd encBool encUnary)) encBool by fun_prop)
    ((show ComputableInPolyTime (fun q : FROSTForkFinalInput F × (Bool × ℕ) => q.2.2)
      _ encUnary by fun_prop).prod
      (computableInPolyTime_frostROLookupWord.comp (show ComputableInPolyTime
        (fun q : FROSTForkFinalInput F × (Bool × ℕ) => (q.1.1.2.2, q.2))
        _ (encProd encFROSTForkBanks (encProd encBool encUnary)) by fun_prop)))
    ((ComputableInPolyTime.length_list' (show ComputableInPolyTime
      (fun q : FROSTForkFinalInput F × (Bool × ℕ) => q.1.1.2.2.1)
      (encProd (encFROSTForkFinalInput F) (encProd encBool encUnary)) (encList encBits)
      by fun_prop)).prod
      (show ComputableInPolyTime (fun _ : FROSTForkFinalInput F × (Bool × ℕ) => ([] : List Bool))
        _ encBits by fun_prop))
  exact ComputableInPolyTime.optionElimWithInput hlook hnone htag

private theorem computableInPolyTime_frostForkFinal :
    ComputableInPolyTime
      (fun x : FROSTForkFinalInput F => F.frostForkFinal x.1.1 x.1.2.1 x.1.2.2 x.2)
      (encFROSTForkFinalInput F) (encProd encUnary (encProd encBits encBits)) := by
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hmsg : ComputableInPolyTime
      (fun x : FROSTForkFinalInput F => ((Decoder.bits.pair Decoder.bits).decode x.2.1).1)
      (encFROSTForkFinalInput F) encBits := by fun_prop
  have htz : ComputableInPolyTime
      (fun x : FROSTForkFinalInput F =>
        (Decoder.bits.pair Decoder.bits).decode ((Decoder.bits.pair Decoder.bits).decode x.2.1).2)
      (encFROSTForkFinalInput F) (encProd encBits encBits) := by fun_prop
  have hch := F.computableInPolyTime_frostForkFinalCh
  have hlt := ComputableInPolyTime.unary_lt' ((ComputableInPolyTime.fst _ _).comp hch)
    (ComputableInPolyTime.length_list' (show ComputableInPolyTime
      (fun x : FROSTForkFinalInput F => x.1.2.2.1)
      (encFROSTForkFinalInput F) (encList encBits) by fun_prop))
  have hve := F.computableInPolyTime_encodeSchnorrVerify.comp
    ((show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.1.1)
        (encFROSTForkFinalInput F) F.encDesc by fun_prop).prod
      ((show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.1.2.1)
          (encFROSTForkFinalInput F) encBits by fun_prop).prod
        (((ComputableInPolyTime.fst encBits encBits).comp htz).prod
          (((ComputableInPolyTime.snd encUnary encBits).comp hch).prod
            ((ComputableInPolyTime.snd encBits encBits).comp htz)))))
  have hchk := ComputableInPolyTime.bool_and.comp (hlt.prod hve)
  have hsucc := ((ComputableInPolyTime.unary_add' ((ComputableInPolyTime.fst _ _).comp hch)
    (ComputableInPolyTime.const 1))).prod
    (((ComputableInPolyTime.snd encUnary encBits).comp hch).prod
      ((ComputableInPolyTime.snd encBits encBits).comp htz))
  have hmem := ComputableInPolyTime.contains
    (show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.2.2.2.1)
      (encFROSTForkFinalInput F) (encList encBits) by fun_prop) hmsg
  have hzero : ComputableInPolyTime (fun _ : FROSTForkFinalInput F => (0, ([] : List Bool), []))
      (encFROSTForkFinalInput F) (encProd encUnary (encProd encBits encBits)) := by fun_prop
  exact ComputableInPolyTime.ite' hmem hzero (ComputableInPolyTime.ite' hchk hsucc hzero)

private noncomputable def frostForkPass (isElem : F.Desc × List Bool → Bool)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg : ℕ) (static : FROSTForkStatic F) (tape : ℕ × List Bool × List Bool)
    (banks : FROSTForkBanks) : ProbComp (ℕ × List Bool × List Bool) :=
  F.frostForkFinal static.1 static.2.2.2.2.1 banks <$>
    F.frostForkRun isElem machine c deg (tape, static, banks)

private theorem isPPTOn_frostForkPass
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg : ℕ)
    (hmachine : IsOraclePPTOn (encProd encBits encBits) encBits fun p =>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2) :
    IsPPTOn (encFROSTForkCaller F) (encProd encUnary (encProd encBits encBits))
      (fun caller => F.frostForkPass isElem machine c deg caller.2.1 caller.1 caller.2.2) := by
  have hrun := F.isPPTOn_frostForkRun hisElem hmem machine c deg hmachine
  have hpost : ComputableInPolyTime
      (fun p : FROSTForkCaller F × (List Bool × FROSTForkState) =>
        F.frostForkFinal p.1.2.1.1 p.1.2.1.2.2.2.2.1 p.1.2.2 p.2)
      (encProd (encFROSTForkCaller F) (encProd encBits encFROSTForkState))
      (encProd encUnary (encProd encBits encBits)) :=
    F.computableInPolyTime_frostForkFinal.comp (show ComputableInPolyTime
      (fun p : FROSTForkCaller F × (List Bool × FROSTForkState) =>
        ((p.1.2.1.1, p.1.2.1.2.2.2.2.1, p.1.2.2), p.2))
      (encProd (encFROSTForkCaller F) (encProd encBits encFROSTForkState))
      (encFROSTForkFinalInput F) by fun_prop)
  unfold frostForkPass
  exact IsPPTOn.map_with hrun hpost

private def frostForkOutput (d : F.Desc) (answers answers' : List (List Bool))
    (r₁ r₂ : ℕ × List Bool × List Bool) : List Bool :=
  if !(r₁.1 == 0) && (r₂.1 == r₁.1) &&
      !(answers.getD (r₁.1 - 1) [] == answers'.getD (r₁.1 - 1) []) then
    (extractNat (F.order d) (ofBits r₁.2.1) (ofBits r₁.2.2)
      (ofBits r₂.2.1) (ofBits r₂.2.2)).bits
  else []

private abbrev FROSTForkOutInput :=
  F.Desc × List (List Bool) × List (List Bool) ×
    (ℕ × List Bool × List Bool) × (ℕ × List Bool × List Bool)

private abbrev encFROSTForkOutInput (F : PrimeOrderGroupFamily) :
    FROSTForkOutInput F ↪ List Bool :=
  encProd F.encDesc (encProd (encList encBits) (encProd (encList encBits)
    (encProd (encProd encUnary (encProd encBits encBits))
      (encProd encUnary (encProd encBits encBits)))))

private theorem computableInPolyTime_frostForkOutput :
    ComputableInPolyTime
      (fun x : FROSTForkOutInput F => F.frostForkOutput x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encFROSTForkOutInput F) encBits := by
  have hi : ComputableInPolyTime (fun x : FROSTForkOutInput F => x.2.2.2.1.1 - 1)
      (encFROSTForkOutInput F) encUnary :=
    ComputableInPolyTime.unary_sub'
      (show ComputableInPolyTime (fun x : FROSTForkOutInput F => x.2.2.2.1.1)
        (encFROSTForkOutInput F) encUnary by fun_prop)
      (ComputableInPolyTime.const 1)
  have hg₁ := ComputableInPolyTime.listGetDWithInput
    (show ComputableInPolyTime (fun x : FROSTForkOutInput F => x.2.1)
      (encFROSTForkOutInput F) (encList encBits) by fun_prop) hi []
  have hg₂ := ComputableInPolyTime.listGetDWithInput
    (show ComputableInPolyTime (fun x : FROSTForkOutInput F => x.2.2.1)
      (encFROSTForkOutInput F) (encList encBits) by fun_prop) hi []
  have hex := computableInPolyTime_extractNat
    (show ComputableInPolyTime (fun x : FROSTForkOutInput F => x.1)
      (encFROSTForkOutInput F) F.encDesc by fun_prop)
    (ComputableInPolyTime.bitsToNat.comp (show ComputableInPolyTime
      (fun x : FROSTForkOutInput F => x.2.2.2.1.2.1) (encFROSTForkOutInput F) encBits by
      fun_prop))
    (ComputableInPolyTime.bitsToNat.comp (show ComputableInPolyTime
      (fun x : FROSTForkOutInput F => x.2.2.2.1.2.2) (encFROSTForkOutInput F) encBits by
      fun_prop))
    (ComputableInPolyTime.bitsToNat.comp (show ComputableInPolyTime
      (fun x : FROSTForkOutInput F => x.2.2.2.2.2.1) (encFROSTForkOutInput F) encBits by
      fun_prop))
    (ComputableInPolyTime.bitsToNat.comp (show ComputableInPolyTime
      (fun x : FROSTForkOutInput F => x.2.2.2.2.2.2) (encFROSTForkOutInput F) encBits by
      fun_prop))
  have hbits := ComputableInPolyTime.natBits.comp hex
  have hcond : ComputableInPolyTime
      (fun x : FROSTForkOutInput F =>
        !(x.2.2.2.1.1 == 0) && (x.2.2.2.2.1 == x.2.2.2.1.1) &&
          !(x.2.1.getD (x.2.2.2.1.1 - 1) [] == x.2.2.1.getD (x.2.2.2.1.1 - 1) []))
      (encFROSTForkOutInput F) encBool := by
    have hc1 := ComputableInPolyTime.bool_not.comp
      ((show ComputableInPolyTime (fun x : FROSTForkOutInput F => x.2.2.2.1.1)
        (encFROSTForkOutInput F) encUnary by fun_prop).beq (ComputableInPolyTime.const 0))
    have hc2 :=
      (show ComputableInPolyTime (fun x : FROSTForkOutInput F => x.2.2.2.2.1)
        (encFROSTForkOutInput F) encUnary by fun_prop).beq
      (show ComputableInPolyTime (fun x : FROSTForkOutInput F => x.2.2.2.1.1)
        (encFROSTForkOutInput F) encUnary by fun_prop)
    have hc3 := ComputableInPolyTime.bool_not.comp (hg₁.beq hg₂)
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)
  exact ComputableInPolyTime.ite' hcond hbits
    (show ComputableInPolyTime (fun _ : FROSTForkOutInput F => ([] : List Bool))
      (encFROSTForkOutInput F) encBits by fun_prop)

private theorem computableInPolyTime_frostCorruptValid {α : Type} {enc : α ↪ List Bool}
    {parties threshold : α → ℕ} {corrupt : α → List ℕ}
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hc : ComputableInPolyTime corrupt enc (encList encNat)) :
    ComputableInPolyTime (fun a => frostCorruptValid (parties a) (threshold a) (corrupt a))
      enc encBool := by
  unfold frostCorruptValid
  have hall := computableInPolyTime_nodupBoundList hp hc
  have hlen := ComputableInPolyTime.unary_lt' ((ComputableInPolyTime.length encNat).comp hc) ht
  exact ComputableInPolyTime.bool_and.comp (hall.prod hlen)

/-- Native two-pass forking discrete-logarithm adversary built from a `FROSTForger`'s
saved-coin replay machine. -/
public noncomputable def frostDiscreteLogAdversary (isElem : F.Desc × List Bool → Bool)
    (parties threshold width : ℕ → ℕ) (A : F.FROSTForger)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg keyC keyD : ℕ) (n : ℕ) (dpk : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (corrupt, st1) ← A.chooseCorrupt n dpk.1
  if frostCorruptValid (parties n) (threshold n) corrupt = true then
    let rawShares ← OracleComp.replicate (threshold n - 1) (F.sampleExp n dpk.1)
    let shareVals := rawShares.map fun x => x % F.order dpk.1
    let augSet := padCorruptIndices (parties n) (threshold n) corrupt
    let vks := (List.range (parties n)).map fun i =>
      F.frostInterpVK dpk.1 dpk.2 augSet shareVals i
    let corruptShares := corrupt.zip (shareVals.take corrupt.length)
    let forgeIn := encFROSTForgeInput ⟨dpk.2, vks, corruptShares, st1⟩
    let budget := savedCoinBudget c deg keyC keyD n
    let qCount := budget * (parties n + 1) + 1
    let coins ← BitString.sampleList budget
    let answers ← OracleComp.replicate qCount (BitString.sampleList (width n))
    let answers' ← OracleComp.replicate qCount (BitString.sampleList (width n))
    let simBundles ← OracleComp.replicate budget
      (F.frostSampleSimBundle n dpk.1 (parties n) (width n))
    let static : FROSTForkStatic F :=
      (dpk.1, parties n, threshold n, width n, dpk.2, vks, corrupt)
    let r₁ ← F.frostForkPass isElem machine c deg static (n, forgeIn, coins)
      ⟨answers, simBundles⟩
    let answers₂ := answers.take (r₁.1 - 1) ++ answers'.drop (r₁.1 - 1)
    let r₂ ← F.frostForkPass isElem machine c deg static (n, forgeIn, coins)
      ⟨answers₂, simBundles⟩
    return F.frostForkOutput dpk.1 answers answers' r₁ r₂
  else
    return []

private abbrev DLStageInput := (ℕ × F.Desc × List Bool) × (List ℕ × List Bool)

private abbrev encDLStageInput (F : PrimeOrderGroupFamily) : DLStageInput F ↪ List Bool :=
  encProd (encProd encUnary (encProd F.encDesc encBits)) (encProd (encList encNat) encBits)

private theorem computableInPolyTime_dlShareVals :
    ComputableInPolyTime
      (fun y : DLStageInput F × List ℕ => y.2.map fun x => x % F.order y.1.1.2.1)
      (encProd (encDLStageInput F) (encList encNat)) (encList encNat) := by
  have hq : ComputableInPolyTime (fun y : DLStageInput F × List ℕ => F.order y.1.1.2.1)
      (encProd (encDLStageInput F) (encList encNat)) encNat :=
    F.computableInPolyTime_order.comp (by fun_prop)
  exact ComputableInPolyTime.mapWithInput
    (show ComputableInPolyTime (fun y : DLStageInput F × List ℕ => y.2)
      (encProd (encDLStageInput F) (encList encNat)) (encList encNat) by fun_prop)
    (ComputableInPolyTime.binary_mod'
      (show ComputableInPolyTime (fun z : (DLStageInput F × List ℕ) × ℕ => z.2)
        (encProd (encProd (encDLStageInput F) (encList encNat)) encNat) encNat by fun_prop)
      (hq.comp (show ComputableInPolyTime (fun z : (DLStageInput F × List ℕ) × ℕ => z.1)
        (encProd (encProd (encDLStageInput F) (encList encNat)) encNat)
        (encProd (encDLStageInput F) (encList encNat)) by fun_prop)))

private theorem computableInPolyTime_dlVks
    {parties threshold : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary) :
    ComputableInPolyTime
      (fun y : DLStageInput F × List ℕ =>
        let shareVals := y.2.map fun x => x % F.order y.1.1.2.1
        let augSet := padCorruptIndices (parties y.1.1.1) (threshold y.1.1.1) y.1.2.1
        (List.range (parties y.1.1.1)).map fun i =>
          F.frostInterpVK y.1.1.2.1 y.1.1.2.2 augSet shareVals i)
      (encProd (encDLStageInput F) (encList encNat)) (encList encBits) := by
  have hsh := F.computableInPolyTime_dlShareVals
  have haug := computableInPolyTime_padCorruptIndices
    (hparties.comp (show ComputableInPolyTime (fun y : DLStageInput F × List ℕ => y.1.1.1)
      (encProd (encDLStageInput F) (encList encNat)) encUnary by fun_prop))
    (hthresh.comp (show ComputableInPolyTime (fun y : DLStageInput F × List ℕ => y.1.1.1)
      (encProd (encDLStageInput F) (encList encNat)) encUnary by fun_prop))
    (show ComputableInPolyTime (fun y : DLStageInput F × List ℕ => y.1.2.1)
      (encProd (encDLStageInput F) (encList encNat)) (encList encNat) by fun_prop)
  have hrng := ComputableInPolyTime.reencodeList
    (ComputableInPolyTime.range.comp (hparties.comp (show ComputableInPolyTime
      (fun y : DLStageInput F × List ℕ => y.1.1.1)
      (encProd (encDLStageInput F) (encList encNat)) encUnary by fun_prop)))
    ComputableInPolyTime.unary_to_binary
  exact ComputableInPolyTime.mapWithInput hrng
    (F.computableInPolyTime_frostInterpVK
      (show ComputableInPolyTime (fun p : (DLStageInput F × List ℕ) × ℕ => p.1.1.1.2.1)
        (encProd (encProd (encDLStageInput F) (encList encNat)) encNat) F.encDesc by fun_prop)
      (show ComputableInPolyTime (fun p : (DLStageInput F × List ℕ) × ℕ => p.1.1.1.2.2)
        (encProd (encProd (encDLStageInput F) (encList encNat)) encNat) encBits by fun_prop)
      (haug.comp (show ComputableInPolyTime (fun p : (DLStageInput F × List ℕ) × ℕ => p.1)
        (encProd (encProd (encDLStageInput F) (encList encNat)) encNat)
        (encProd (encDLStageInput F) (encList encNat)) by fun_prop))
      (hsh.comp (show ComputableInPolyTime (fun p : (DLStageInput F × List ℕ) × ℕ => p.1)
        (encProd (encProd (encDLStageInput F) (encList encNat)) encNat)
        (encProd (encDLStageInput F) (encList encNat)) by fun_prop))
      (show ComputableInPolyTime (fun p : (DLStageInput F × List ℕ) × ℕ => p.2)
        (encProd (encProd (encDLStageInput F) (encList encNat)) encNat) encNat by fun_prop))

private theorem computableInPolyTime_dlForgeIn
    {parties threshold : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary) :
    ComputableInPolyTime
      (fun y : DLStageInput F × List ℕ =>
        let shareVals := y.2.map fun x => x % F.order y.1.1.2.1
        let augSet := padCorruptIndices (parties y.1.1.1) (threshold y.1.1.1) y.1.2.1
        let vks := (List.range (parties y.1.1.1)).map fun i =>
          F.frostInterpVK y.1.1.2.1 y.1.1.2.2 augSet shareVals i
        let corruptShares := y.1.2.1.zip (shareVals.take y.1.2.1.length)
        encFROSTForgeInput ⟨y.1.1.2.2, vks, corruptShares, y.1.2.2⟩)
      (encProd (encDLStageInput F) (encList encNat)) encBits := by
  have hsh := F.computableInPolyTime_dlShareVals
  have hvks := F.computableInPolyTime_dlVks hparties hthresh
  have hcs := (ComputableInPolyTime.zip encNat encNat).comp
    ((show ComputableInPolyTime (fun y : DLStageInput F × List ℕ => y.1.2.1)
      _ (encList encNat) by fun_prop).prod
      ((ComputableInPolyTime.takeUnary encNat).comp
        (hsh.prod (ComputableInPolyTime.length_list' (show ComputableInPolyTime
          (fun y : DLStageInput F × List ℕ => y.1.2.1) _ (encList encNat) by fun_prop)))))
  exact (ComputableInPolyTime.encoding_comp
    ((show ComputableInPolyTime (fun y : DLStageInput F × List ℕ => y.1.1.2.2)
        (encProd (encDLStageInput F) (encList encNat)) encBits by fun_prop).prod
      (hvks.prod (hcs.prod (show ComputableInPolyTime
        (fun y : DLStageInput F × List ℕ => y.1.2.2)
        (encProd (encDLStageInput F) (encList encNat)) encBits by fun_prop))))).of_enc_eq
    fun _ => rfl

private abbrev FROSTDLSimIn :=
  (((DLStageInput F × List ℕ) × List Bool) × List (List Bool)) × List (List Bool)

private abbrev encFROSTDLSimIn (F : PrimeOrderGroupFamily) : FROSTDLSimIn F ↪ List Bool :=
  encProd (encProd (encProd (encProd (encDLStageInput F) (encList encNat)) encBits)
    (encList encBits)) (encList encBits)

private abbrev FROSTDLPass1In :=
  FROSTDLSimIn F × List FROSTSimBundle

private abbrev encFROSTDLPass1In (F : PrimeOrderGroupFamily) : FROSTDLPass1In F ↪ List Bool :=
  encProd (encFROSTDLSimIn F) (encList encFROSTSimBundle)

private abbrev FROSTDLPass2In :=
  FROSTDLPass1In F × (ℕ × List Bool × List Bool)

private abbrev encFROSTDLPass2In (F : PrimeOrderGroupFamily) : FROSTDLPass2In F ↪ List Bool :=
  encProd (encFROSTDLPass1In F) (encProd encUnary (encProd encBits encBits))

private theorem computableInPolyTime_dlCaller1
    {parties threshold width : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ComputableInPolyTime
      (fun p : FROSTDLPass1In F =>
        let raw := p.1.1.1.1
        let d := raw.1.1.2.1
        let shareVals := raw.2.map fun v => v % F.order d
        let augSet := padCorruptIndices (parties raw.1.1.1) (threshold raw.1.1.1) raw.1.2.1
        let vks := (List.range (parties raw.1.1.1)).map fun i =>
          F.frostInterpVK d raw.1.1.2.2 augSet shareVals i
        ((raw.1.1.1, encFROSTForgeInput ⟨raw.1.1.2.2, vks,
          raw.1.2.1.zip (shareVals.take raw.1.2.1.length), raw.1.2.2⟩, p.1.1.1.2),
          (d, parties raw.1.1.1, threshold raw.1.1.1, width raw.1.1.1, raw.1.1.2.2, vks,
            raw.1.2.1),
          (p.1.1.2, p.2)))
      (encFROSTDLPass1In F) (encFROSTForkCaller F) := by
  have hfin := F.computableInPolyTime_dlForgeIn hparties hthresh
  have hvks := (F.computableInPolyTime_dlVks hparties hthresh).comp
    (show ComputableInPolyTime (fun p : FROSTDLPass1In F => p.1.1.1.1)
      (encFROSTDLPass1In F) (encProd (encDLStageInput F) (encList encNat)) by fun_prop)
  have hrn : ComputableInPolyTime (fun p : FROSTDLPass1In F => p.1.1.1.1.1.1.1)
      (encFROSTDLPass1In F) encUnary := by fun_prop
  have hst : ComputableInPolyTime
      (fun p : FROSTDLPass1In F =>
        let raw := p.1.1.1.1
        let d := raw.1.1.2.1
        let shareVals := raw.2.map fun v => v % F.order d
        let augSet := padCorruptIndices (parties raw.1.1.1) (threshold raw.1.1.1) raw.1.2.1
        let vks := (List.range (parties raw.1.1.1)).map fun i =>
          F.frostInterpVK d raw.1.1.2.2 augSet shareVals i
        (d, parties raw.1.1.1, threshold raw.1.1.1, width raw.1.1.1, raw.1.1.2.2, vks,
          raw.1.2.1)) (encFROSTDLPass1In F) (encFROSTForkStatic F) :=
    (show ComputableInPolyTime (fun p : FROSTDLPass1In F => p.1.1.1.1.1.1.2.1)
      (encFROSTDLPass1In F) F.encDesc by fun_prop).prod
      ((hparties.comp hrn).prod ((hthresh.comp hrn).prod ((hwidth.comp hrn).prod
        ((show ComputableInPolyTime (fun p : FROSTDLPass1In F => p.1.1.1.1.1.1.2.2)
          (encFROSTDLPass1In F) encBits by fun_prop).prod
          (hvks.prod (show ComputableInPolyTime (fun p : FROSTDLPass1In F => p.1.1.1.1.1.2.1)
            (encFROSTDLPass1In F) (encList encNat) by fun_prop))))))
  exact (hrn.prod
    ((hfin.comp (show ComputableInPolyTime (fun p : FROSTDLPass1In F => p.1.1.1.1)
      (encFROSTDLPass1In F) (encProd (encDLStageInput F) (encList encNat)) by fun_prop)).prod
      (show ComputableInPolyTime (fun p : FROSTDLPass1In F => p.1.1.1.2)
        (encFROSTDLPass1In F) encBits by fun_prop))).prod
    (hst.prod (show ComputableInPolyTime (fun p : FROSTDLPass1In F => (p.1.1.2, p.2))
      (encFROSTDLPass1In F) encFROSTForkBanks by fun_prop))

private theorem computableInPolyTime_dlCaller2
    {parties threshold width : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ComputableInPolyTime
      (fun p : FROSTDLPass2In F =>
        let raw := p.1.1.1.1.1
        let d := raw.1.1.2.1
        let shareVals := raw.2.map fun v => v % F.order d
        let augSet := padCorruptIndices (parties raw.1.1.1) (threshold raw.1.1.1) raw.1.2.1
        let vks := (List.range (parties raw.1.1.1)).map fun i =>
          F.frostInterpVK d raw.1.1.2.2 augSet shareVals i
        let forgeIn := encFROSTForgeInput ⟨raw.1.1.2.2, vks,
          raw.1.2.1.zip (shareVals.take raw.1.2.1.length), raw.1.2.2⟩
        let answers₂ := p.1.1.1.2.take (p.2.1 - 1) ++ p.1.1.2.drop (p.2.1 - 1)
        ((raw.1.1.1, forgeIn, p.1.1.1.1.2),
          (d, parties raw.1.1.1, threshold raw.1.1.1, width raw.1.1.1, raw.1.1.2.2, vks,
            raw.1.2.1),
          (answers₂, p.1.2)))
      (encFROSTDLPass2In F) (encFROSTForkCaller F) := by
  have hidx : ComputableInPolyTime (fun p : FROSTDLPass2In F => p.2.1 - 1)
      (encFROSTDLPass2In F) encUnary :=
    ComputableInPolyTime.unary_sub'
      (show ComputableInPolyTime (fun p : FROSTDLPass2In F => p.2.1)
        (encFROSTDLPass2In F) encUnary by fun_prop)
      (ComputableInPolyTime.const 1)
  have hspl : ComputableInPolyTime
      (fun p : FROSTDLPass2In F => p.1.1.1.2.take (p.2.1 - 1) ++ p.1.1.2.drop (p.2.1 - 1))
      (encFROSTDLPass2In F) (encList encBits) :=
    (ComputableInPolyTime.listAppend encBits).comp
      (((ComputableInPolyTime.takeUnary encBits).comp
        ((show ComputableInPolyTime (fun p : FROSTDLPass2In F => p.1.1.1.2)
          (encFROSTDLPass2In F) (encList encBits) by fun_prop).prod hidx)).prod
        ((ComputableInPolyTime.dropUnary (encA := encBits)).comp
          ((show ComputableInPolyTime (fun p : FROSTDLPass2In F => p.1.1.2)
            (encFROSTDLPass2In F) (encList encBits) by fun_prop).prod hidx)))
  have hc1p := (F.computableInPolyTime_dlCaller1 hparties hthresh hwidth).comp
    (show ComputableInPolyTime (fun p : FROSTDLPass2In F => p.1)
      (encFROSTDLPass2In F) (encFROSTDLPass1In F) by fun_prop)
  exact ((ComputableInPolyTime.fst (encProd encUnary (encProd encBits encBits))
      (encProd (encFROSTForkStatic F) encFROSTForkBanks)).comp hc1p).prod
    (((ComputableInPolyTime.fst (encFROSTForkStatic F) encFROSTForkBanks).comp
      ((ComputableInPolyTime.snd (encProd encUnary (encProd encBits encBits))
        (encProd (encFROSTForkStatic F) encFROSTForkBanks)).comp hc1p)).prod
      (hspl.prod (show ComputableInPolyTime (fun p : FROSTDLPass2In F => p.1.2)
        (encFROSTDLPass2In F) (encList encFROSTSimBundle) by fun_prop)))

private theorem isPPTOn_frostDL_tail
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {parties threshold width : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg keyC keyD : ℕ)
    (hmachine : IsOraclePPTOn (encProd encBits encBits) encBits fun p =>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2) :
    IsPPTOn (encFROSTDLSimIn F) encBits fun s => do
      let x := s.1.1.1.1
      let shareVals := s.1.1.1.2.map fun v => v % F.order x.1.2.1
      let augSet := padCorruptIndices (parties x.1.1) (threshold x.1.1) x.2.1
      let vks := (List.range (parties x.1.1)).map fun i =>
        F.frostInterpVK x.1.2.1 x.1.2.2 augSet shareVals i
      let corruptShares := x.2.1.zip (shareVals.take x.2.1.length)
      let forgeIn := encFROSTForgeInput ⟨x.1.2.2, vks, corruptShares, x.2.2⟩
      let budget := savedCoinBudget c deg keyC keyD x.1.1
      let simBundles ← OracleComp.replicate budget
        (F.frostSampleSimBundle x.1.1 x.1.2.1 (parties x.1.1) (width x.1.1))
      let static : FROSTForkStatic F :=
        (x.1.2.1, parties x.1.1, threshold x.1.1, width x.1.1, x.1.2.2, vks, x.2.1)
      let r₁ ← F.frostForkPass isElem machine c deg static (x.1.1, forgeIn, s.1.1.2)
        ⟨s.1.2, simBundles⟩
      let answers₂ := s.1.2.take (r₁.1 - 1) ++ s.2.drop (r₁.1 - 1)
      let r₂ ← F.frostForkPass isElem machine c deg static (x.1.1, forgeIn, s.1.1.2)
        ⟨answers₂, simBundles⟩
      return F.frostForkOutput x.1.2.1 s.1.2 s.2 r₁ r₂ := by
  have hn4 : ComputableInPolyTime (fun p : FROSTDLSimIn F => p.1.1.1.1.1.1)
      (encFROSTDLSimIn F) encUnary := by fun_prop
  have hbudget : ComputableInPolyTime
      (fun p : FROSTDLSimIn F => savedCoinBudget c deg keyC keyD p.1.1.1.1.1.1)
      (encFROSTDLSimIn F) encUnary := by unfold savedCoinBudget; fun_prop
  have hsimArg := hn4.prod ((show ComputableInPolyTime
    (fun p : FROSTDLSimIn F => p.1.1.1.1.1.2.1) (encFROSTDLSimIn F) F.encDesc by fun_prop).prod
    ((hparties.comp hn4).prod (hwidth.comp hn4)))
  have hsimStep : IsPPTOn (encFROSTDLSimIn F) encFROSTSimBundle
      (fun p => F.frostSampleSimBundle p.1.1.1.1.1.1 p.1.1.1.1.1.2.1 (parties p.1.1.1.1.1.1)
        (width p.1.1.1.1.1.1)) :=
    IsPPTOn.preprocess F.isPPTOn_frostSampleSimBundle hsimArg
  refine (IsPPTOn.replicate hsimStep hbudget).bind_with ?_
  have hpass := F.isPPTOn_frostForkPass hisElem hmem machine c deg hmachine
  refine (IsPPTOn.preprocess hpass (F.computableInPolyTime_dlCaller1 hparties hthresh
    hwidth)).bind_with ?_
  refine (IsPPTOn.preprocess hpass (F.computableInPolyTime_dlCaller2 hparties hthresh
    hwidth)).bind_with ?_
  exact (F.computableInPolyTime_frostForkOutput.comp (show ComputableInPolyTime
    (fun p : FROSTDLPass2In F × (ℕ × List Bool × List Bool) =>
      (p.1.1.1.1.1.1.1.1.2.1, p.1.1.1.1.2, p.1.1.1.2, p.1.2, p.2))
    (encProd (encFROSTDLPass2In F) (encProd encUnary (encProd encBits encBits)))
    (encFROSTForkOutInput F) by fun_prop)).isPPTOn

private theorem isPPTOn_frostDiscreteLogAdversary_branch
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {parties threshold width : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg keyC keyD : ℕ)
    (hmachine : IsOraclePPTOn (encProd encBits encBits) encBits fun p =>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2) :
    IsPPTOn (encDLStageInput F) encBits fun x => do
      let rawShares ← OracleComp.replicate (threshold x.1.1 - 1) (F.sampleExp x.1.1 x.1.2.1)
      let shareVals := rawShares.map fun v => v % F.order x.1.2.1
      let augSet := padCorruptIndices (parties x.1.1) (threshold x.1.1) x.2.1
      let vks := (List.range (parties x.1.1)).map fun i =>
        F.frostInterpVK x.1.2.1 x.1.2.2 augSet shareVals i
      let corruptShares := x.2.1.zip (shareVals.take x.2.1.length)
      let forgeIn := encFROSTForgeInput ⟨x.1.2.2, vks, corruptShares, x.2.2⟩
      let budget := savedCoinBudget c deg keyC keyD x.1.1
      let qCount := budget * (parties x.1.1 + 1) + 1
      let coins ← BitString.sampleList budget
      let answers ← OracleComp.replicate qCount (BitString.sampleList (width x.1.1))
      let answers' ← OracleComp.replicate qCount (BitString.sampleList (width x.1.1))
      let simBundles ← OracleComp.replicate budget
        (F.frostSampleSimBundle x.1.1 x.1.2.1 (parties x.1.1) (width x.1.1))
      let static : FROSTForkStatic F :=
        (x.1.2.1, parties x.1.1, threshold x.1.1, width x.1.1, x.1.2.2, vks, x.2.1)
      let r₁ ← F.frostForkPass isElem machine c deg static (x.1.1, forgeIn, coins)
        ⟨answers, simBundles⟩
      let answers₂ := answers.take (r₁.1 - 1) ++ answers'.drop (r₁.1 - 1)
      let r₂ ← F.frostForkPass isElem machine c deg static (x.1.1, forgeIn, coins)
        ⟨answers₂, simBundles⟩
      return F.frostForkOutput x.1.2.1 answers answers' r₁ r₂ := by
  have hraw : IsPPTOn (encDLStageInput F) (encList encNat)
      (fun x : DLStageInput F =>
        OracleComp.replicate (threshold x.1.1 - 1) (F.sampleExp x.1.1 x.1.2.1)) :=
    IsPPTOn.replicate
      (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
      (ComputableInPolyTime.unary_sub' (hthresh.comp (by fun_prop)) (ComputableInPolyTime.const 1))
  refine hraw.bind_with ?_
  have hparties1 : ComputableInPolyTime (fun y : DLStageInput F × List ℕ => parties y.1.1.1)
      (encProd (encDLStageInput F) (encList encNat)) encUnary := hparties.comp (by fun_prop)
  have hbudget : ComputableInPolyTime
      (fun y : DLStageInput F × List ℕ => savedCoinBudget c deg keyC keyD y.1.1.1)
      (encProd (encDLStageInput F) (encList encNat)) encUnary := by unfold savedCoinBudget; fun_prop
  have hqCount := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' hbudget
      (ComputableInPolyTime.unary_add' hparties1 (ComputableInPolyTime.const 1)))
    (ComputableInPolyTime.const 1)
  refine (ComputableInPolyTime.sampleList hbudget).bind_with ?_
  have hq2 := hqCount.comp (show ComputableInPolyTime
    (fun p : (DLStageInput F × List ℕ) × List Bool => p.1)
    (encProd (encProd (encDLStageInput F) (encList encNat)) encBits)
    (encProd (encDLStageInput F) (encList encNat)) by fun_prop)
  have hw2 : ComputableInPolyTime
      (fun p : (DLStageInput F × List ℕ) × List Bool => width p.1.1.1.1)
      (encProd (encProd (encDLStageInput F) (encList encNat)) encBits) encUnary :=
    hwidth.comp (by fun_prop)
  refine (IsPPTOn.replicate (ComputableInPolyTime.sampleList hw2) hq2).bind_with ?_
  refine (IsPPTOn.replicate (ComputableInPolyTime.sampleList (hw2.comp (by fun_prop)))
    (hq2.comp (by fun_prop))).bind_with ?_
  exact F.isPPTOn_frostDL_tail hisElem hmem hparties hthresh hwidth machine c deg keyC keyD hmachine

/-- **Strict uniform PPT certificate** for `frostDiscreteLogAdversary`. -/
public theorem isPPTOn_frostDiscreteLogAdversary
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {parties threshold width : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {A : F.FROSTForger} (hA : A.IsPPT)
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg keyC keyD : ℕ)
    (hmachine : IsOraclePPTOn (encProd encBits encBits) encBits fun p =>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.frostDiscreteLogAdversary isElem parties threshold width A
        machine c deg keyC keyD input.1 input.2) := by
  have hch : IsPPTOn (encProd encUnary (encProd F.encDesc encBits))
      (encProd (encList encNat) encBits)
      (fun input : ℕ × F.Desc × List Bool => A.chooseCorrupt input.1 input.2.1) :=
    IsPPTOn.preprocess hA.1 (show ComputableInPolyTime
      (fun input : ℕ × F.Desc × List Bool => (input.1, input.2.1))
      (encProd encUnary (encProd F.encDesc encBits))
      (encProd encUnary F.encDesc) by fun_prop)
  refine hch.bind_with ?_
  have hval : ComputableInPolyTime
      (fun x : DLStageInput F =>
        decide (frostCorruptValid (parties x.1.1) (threshold x.1.1) x.2.1 = true))
      (encDLStageInput F) encBool := by
    have hc := computableInPolyTime_frostCorruptValid
      (hparties.comp (show ComputableInPolyTime (fun x : DLStageInput F => x.1.1)
        (encDLStageInput F) encUnary by fun_prop))
      (hthresh.comp (show ComputableInPolyTime (fun x : DLStageInput F => x.1.1)
        (encDLStageInput F) encUnary by fun_prop))
      (show ComputableInPolyTime (fun x : DLStageInput F => x.2.1)
        (encDLStageInput F) (encList encNat) by fun_prop)
    exact hc.of_enc_eq fun _ => by simp [Bool.decide_eq_true]
  exact IsPPTOn.ite hval
    (F.isPPTOn_frostDiscreteLogAdversary_branch hisElem hmem hparties hthresh hwidth
      machine c deg keyC keyD hmachine)
    ((ComputableInPolyTime.const ([] : List Bool)).isPPTOn)

/-! ## 5. Forking reduction and EUF-CMA security theorem -/

private lemma frostKeyTupleOfPoly_vks_getD
    (d : F.Desc) (parties : ℕ) (f : Polynomial (ZMod (F.order d))) :
    let tup := F.frostKeyTupleOfPoly d parties f
    ∀ i < parties,
      tup.2.1.getD i [] = F.encode d ((tup.2.2.getD i 0 : ZMod (F.order d)) • F.generator d) := by
  intro tup i hi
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

private lemma length_encNat_mem_encList_le (l : List ℕ) {a : ℕ} (ha : a ∈ l) :
    (encNat a).length ≤ (encList encNat l).length := by
  have hmem : (encNat a).length ∈ l.map (fun x => (encNat x).length) :=
    List.mem_map.mpr ⟨a, ha, rfl⟩
  exact (List.le_sum_of_mem hmem).trans (sum_length_le_length_encList encNat l)

private lemma length_encFROSTForgeInput_le_of_bounds
    (inp : FROSTForgeInput) (Bpk Bst Bi Bs Bn : ℕ)
    (hpk : inp.pk.length ≤ Bpk) (hst : inp.state.length ≤ Bst)
    (hvl : inp.vks.length ≤ Bn) (hvks : ∀ vk ∈ inp.vks, vk.length ≤ Bpk)
    (hcl : inp.corruptShares.length ≤ Bn)
    (hcs : ∀ p ∈ inp.corruptShares, (encNat p.1).length ≤ Bi ∧ (encNat p.2).length ≤ Bs) :
    (encFROSTForgeInput inp).length ≤
      2 * Bpk + 1 + (2 * (Bn * (2 * Bpk + 1)) + 1 +
        (2 * (Bn * (2 * (2 * Bi + 1 + Bs) + 1)) + 1 + Bst)) := by
  have hvkL : (encList encBits inp.vks).length ≤ Bn * (2 * Bpk + 1) :=
    length_encList_le_mul encBits hvl (fun vk hvk => by
      simpa only [encBits_apply] using hvks vk hvk)
  have hcsL : (encList (encProd encNat encNat) inp.corruptShares).length ≤
      Bn * (2 * (2 * Bi + 1 + Bs) + 1) := by
    refine length_encList_le_mul (encProd encNat encNat) hcl (fun p hp => ?_)
    rw [length_encProd]
    have hp' := hcs p hp
    omega
  rw [encFROSTForgeInput_apply, encFROSTForgeInputFields,
    length_encProd, length_encProd, length_encProd]
  simp only [encBits_apply]
  omega

private lemma exists_poly_chooseCorrupt
    {description : ℕ → F.Desc}
    (hdesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {A : F.FROSTForger} (hA : A.IsPPT) :
    ∃ c d, ∀ n corrupt st1,
      (corrupt, st1) ∈ (A.chooseCorrupt n (description n)).eval.support →
        corrupt.length ≤ c * (n + 1) ^ d ∧
        (encList encNat corrupt).length ≤ c * (n + 1) ^ d ∧
        st1.length ≤ c * (n + 1) ^ d := by
  obtain ⟨cD, dD, hD⟩ := polynomiallyBounded_iff_le.mp hdesc
  obtain ⟨cC, dC, hC⟩ := hA.1.length_le
  refine ⟨cC * (2 + 1 + cD + 1) ^ dC, dC * (max dD 1) + dC, fun n corrupt st1 hmem => ?_⟩
  have hlen := hC (n, description n) (corrupt, st1) hmem
  have hd : (F.encDesc (description n)).length ≤ cD * (n + 1) ^ (max dD 1) :=
    (hD n).trans
      (Nat.mul_le_mul_left cD (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left dD 1)))
  have hin : (encProd encUnary F.encDesc (n, description n)).length + 1 ≤
      (2 + 1 + cD + 1) * (n + 1) ^ (max dD 1) := by
    rw [length_encProd, encUnary_apply, List.length_replicate]
    have h1 : n ≤ (n + 1) ^ (max dD 1) := by
      calc n ≤ n + 1 := Nat.le_succ n
        _ = (n + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + 1) ^ (max dD 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
    have h2 : 1 ≤ (n + 1) ^ (max dD 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  have hpow : ((encProd encUnary F.encDesc (n, description n)).length + 1) ^ dC ≤
      ((2 + 1 + cD + 1) * (n + 1) ^ (max dD 1)) ^ dC := Nat.pow_le_pow_left hin dC
  rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm (max dD 1) dC] at hpow
  have hbd : (encProd (encList encNat) encBits (corrupt, st1)).length ≤
      cC * (2 + 1 + cD + 1) ^ dC * (n + 1) ^ (dC * (max dD 1) + dC) := by
    have hnp : (n + 1) ^ (dC * (max dD 1)) ≤ (n + 1) ^ (dC * (max dD 1) + dC) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_right _ _)
    calc (encProd (encList encNat) encBits (corrupt, st1)).length
        ≤ cC * ((encProd encUnary F.encDesc (n, description n)).length + 1) ^ dC := hlen
      _ ≤ cC * ((2 + 1 + cD + 1) ^ dC * (n + 1) ^ (dC * (max dD 1))) :=
        Nat.mul_le_mul_left _ hpow
      _ = cC * (2 + 1 + cD + 1) ^ dC * (n + 1) ^ (dC * (max dD 1)) := by ring
      _ ≤ cC * (2 + 1 + cD + 1) ^ dC * (n + 1) ^ (dC * (max dD 1) + dC) :=
        Nat.mul_le_mul_left _ hnp
  rw [length_encProd] at hbd
  simp only [encBits_apply] at hbd
  have hc1 : corrupt.length ≤ (encList encNat corrupt).length :=
    length_le_length_encList encNat corrupt
  omega

private theorem exists_poly_max4 (a1 d1 a2 d2 a3 d3 a4 d4 : ℕ) :
    ∃ K M, ∀ n,
      max (a1 * (n + 1) ^ d1)
        (max (a2 * (n + 1) ^ d2) (max (a3 * (n + 1) ^ d3) (a4 * (n + 1) ^ d4))) ≤
        K * (n + 1) ^ M := by
  let K := a1 + a2 + a3 + a4
  let M := d1 + d2 + d3 + d4
  refine ⟨K, M, fun n => ?_⟩
  have hpow := fun a (ha : a ≤ M) => Nat.pow_le_pow_right (Nat.succ_pos n) ha
  have t1 := Nat.mul_le_mul_left a1 (hpow d1 (by omega))
  have t2 := Nat.mul_le_mul_left a2 (hpow d2 (by omega))
  have t3 := Nat.mul_le_mul_left a3 (hpow d3 (by omega))
  have t4 := Nat.mul_le_mul_left a4 (hpow d4 (by omega))
  dsimp only [K]
  rw [add_mul, add_mul, add_mul]
  simp only [Nat.max_le]
  exact ⟨t1.trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))),
    t2.trans (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)),
    t3.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),
    t4.trans (Nat.le_add_left _ _)⟩

private theorem exists_forgeIn_elem_bounds
    {description : ℕ → F.Desc}
    (hdesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {parties : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    {A : F.FROSTForger} (hA : A.IsPPT) :
    ∃ (B : ℕ → ℕ) (K M : ℕ),
      (∀ n, B n ≤ K * (n + 1) ^ M) ∧
      (∀ n, parties n ≤ B n) ∧
      (∀ n (x : F.Carrier (description n)), (F.encode (description n) x).length ≤ B n) ∧
      (∀ n, (encNat (F.order (description n))).length ≤ B n) ∧
      (∀ n corrupt st1, (corrupt, st1) ∈ (A.chooseCorrupt n (description n)).eval.support →
        corrupt.length ≤ B n ∧ (encList encNat corrupt).length ≤ B n ∧ st1.length ≤ B n) := by
  obtain ⟨cD, dD, hD⟩ := polynomiallyBounded_iff_le.mp hdesc
  obtain ⟨Bp, hBp_p, hBp_l⟩ := hparties.polyBounded_length
  obtain ⟨cP, dP, hP⟩ := polynomiallyBounded_iff_le.mp hBp_p
  obtain ⟨cE, dE, hE⟩ := F.exists_length_encode_le
  obtain ⟨Bo, hBo_p, hBo_l⟩ := F.computableInPolyTime_order.polyBounded_length
  obtain ⟨cO, dO, hO⟩ := polynomiallyBounded_iff_le.mp hBo_p
  obtain ⟨cC, dC, hC⟩ := F.exists_poly_chooseCorrupt hdesc hA
  let B := fun n =>
    max (cE * (cD + 1) ^ dE * (n + 1) ^ (dE * dD))
      (max (cO * (cD + 1) ^ dO * (n + 1) ^ (dO * dD))
        (max (cP * (n + 1) ^ dP) (cC * (n + 1) ^ dC)))
  obtain ⟨K, M, hKM⟩ := exists_poly_max4
    (cE * (cD + 1) ^ dE) (dE * dD) (cO * (cD + 1) ^ dO) (dO * dD) cP dP cC dC
  have hd1 : ∀ n, (F.encDesc (description n)).length + 1 ≤ (cD + 1) * (n + 1) ^ dD := fun n => by
    have := hD n; have := Nat.one_le_pow dD (n + 1) (Nat.succ_pos n); nlinarith
  refine ⟨B, K, M, hKM, fun n => ?_, fun n x => ?_, fun n => ?_, fun n corrupt st1 hmem => ?_⟩
  · have h1 := hBp_l n; dsimp only at h1; simp only [encUnary_apply, List.length_replicate] at h1
    exact (h1.trans (hP n)).trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  · have h1 := (hE (description n) x).trans
      (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (hd1 n) dE))
    rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm dD dE] at h1
    exact h1.trans (Nat.le_trans (Nat.le_of_eq (by ring)) (le_max_left _ _))
  · have h0 := (hBo_l (description n)).trans (hO (F.encDesc (description n)).length)
    have h1 := h0.trans (Nat.mul_le_mul_left cO (Nat.pow_le_pow_left (hd1 n) dO))
    rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm dD dO] at h1
    exact h1.trans (Nat.le_trans (Nat.le_of_eq (by ring))
      (le_trans (le_max_left _ _) (le_max_right _ _)))
  · have hch := hC n corrupt st1 hmem
    have hcB : cC * (n + 1) ^ dC ≤ B n :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact ⟨hch.1.trans hcB, hch.2.1.trans hcB, hch.2.2.trans hcB⟩

private theorem exists_forgeIn_length_bound
    {description : ℕ → F.Desc}
    (hdesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {parties : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    {A : F.FROSTForger} (hA : A.IsPPT) :
    ∃ keyC keyD, ∀ n (sk : ZMod (F.order (description n))) (corrupt : List ℕ)
        (st1 : List Bool),
      (corrupt, st1) ∈ (A.chooseCorrupt n (description n)).eval.support →
        ∀ augSet (augShares : List ℕ), (∀ v ∈ augShares, v < F.order (description n)) →
          let pk := F.encode (description n) (sk • F.generator (description n))
          let vks := (List.range (parties n)).map
            (F.frostInterpVK (description n) pk augSet augShares)
          let forgeIn :=
            encFROSTForgeInput ⟨pk, vks, corrupt.zip (augShares.take corrupt.length), st1⟩
          forgeIn.length ≤ keyC * (n + 1) ^ keyD := by
  obtain ⟨B, K, M, hKM, hp, henc, hord, hch_all⟩ :=
    F.exists_forgeIn_elem_bounds hdesc hparties hA
  refine ⟨20 * K ^ 2 + 20 * K + 10, 2 * M,
    fun n sk corrupt st1 hmem augSet augShares hlt => ?_⟩
  intro pk vks forgeIn
  have hch := hch_all n corrupt st1 hmem
  have hvkl : vks.length ≤ B n := by simp [vks, hp]
  have hvkm : ∀ vk ∈ vks, vk.length ≤ B n := by
    intro vk hvk; simp only [vks, List.mem_map] at hvk; rcases hvk with ⟨i, _, rfl⟩
    obtain ⟨x, hx⟩ := F.frostInterpVK_mem_range (description n)
      ⟨sk • F.generator (description n), rfl⟩ augSet augShares i
    rw [← hx]; exact henc n x
  have hcsl : (corrupt.zip (augShares.take corrupt.length)).length ≤ B n :=
    (by simp [List.length_zip] : _ ≤ corrupt.length).trans hch.1
  have hcsm : ∀ p ∈ corrupt.zip (augShares.take corrupt.length),
      (encNat p.1).length ≤ B n ∧ (encNat p.2).length ≤ B n := by
    intro p hpz; have hmemL := List.of_mem_zip hpz
    refine ⟨(length_encNat_mem_encList_le corrupt hmemL.1).trans hch.2.1, ?_⟩
    exact (length_encNat_mono (Nat.le_of_lt (hlt p.2 (List.mem_of_mem_take hmemL.2)))).trans
      (hord n)
  have hstep := length_encFROSTForgeInput_le_of_bounds
    ⟨pk, vks, corrupt.zip (augShares.take corrupt.length), st1⟩ (B n) (B n) (B n) (B n) (B n)
    (henc n _) hch.2.2 hvkl hvkm hcsl hcsm
  have hBn := hKM n
  have hBn2 : B n * B n ≤ K ^ 2 * (n + 1) ^ (2 * M) := by
    calc B n * B n ≤ (K * (n + 1) ^ M) * (K * (n + 1) ^ M) := Nat.mul_le_mul hBn hBn
      _ = K ^ 2 * (n + 1) ^ (2 * M) := by rw [two_mul, pow_add]; ring
  have h1 : 1 ≤ (n + 1) ^ (2 * M) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hMn : (n + 1) ^ M ≤ (n + 1) ^ (2 * M) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have hBK : B n ≤ K * (n + 1) ^ (2 * M) := hBn.trans (Nat.mul_le_mul_left K hMn)
  nlinarith

private lemma pmf_map_eq_bind {α β : Type} (f : α → β) (p : PMF α) :
    p.map f = p.bind fun a => PMF.pure (f a) := rfl

private noncomputable def replicatePMF {α : Type} : ℕ → PMF α → PMF (List α)
  | 0, _ => PMF.pure []
  | k + 1, μ => μ.bind fun x => (replicatePMF k μ).map (fun xs => x :: xs)

private lemma length_eq_of_mem_replicatePMF {α : Type} {k : ℕ} {μ : PMF α} {xs : List α}
    (hxs : xs ∈ (replicatePMF k μ).support) : xs.length = k := by
  induction k generalizing xs with
  | zero => simp [replicatePMF] at hxs; simp [hxs]
  | succ k ih =>
    simp only [replicatePMF, pmf_map_eq_bind, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hxs
    rcases hxs with ⟨x, _, ys, hys, rfl⟩
    simp [ih hys]

private lemma closeTo_replicatePMF {α : Type} {μ ν : PMF α} {ε : ENNReal}
    (h : CloseTo μ ν ε) (k : ℕ) :
    CloseTo (replicatePMF k μ) (replicatePMF k ν) (k * ε) := by
  induction k with
  | zero => simp [replicatePMF, CloseTo.refl]
  | succ k ih =>
    simpa [replicatePMF, Nat.cast_add, add_mul, one_mul, add_comm] using
      CloseTo.bind h (fun _ _ => (ih.map _))

private lemma eval_replicate_eq_replicatePMF {α : Type} (k : ℕ) (p : ProbComp α) :
    ProbComp.eval (OracleComp.replicate k p) = replicatePMF k (ProbComp.eval p) := by
  induction k with
  | zero => simp [OracleComp.replicate_zero, replicatePMF, ProbComp.eval_pure]
  | succ k ih =>
    simp [OracleComp.replicate_succ, replicatePMF, ProbComp.eval_bind, ProbComp.eval_map,
      ih, pmf_map_eq_bind]

private noncomputable def simPairUnif (q : ℕ) [NeZero q] : PMF (ℕ × ℕ) :=
  (PMF.uniformOfFintype (ZMod q)).bind fun u =>
    (PMF.uniformOfFintype (ZMod q)).map fun e => (u.val, e.val)

private lemma replicatePMF_map_zip_eq_sampleNoncesUnif
    (q : ℕ) [NeZero q] :
    ∀ (m : ℕ) (l : List ℕ), l.length ≤ m →
      (replicatePMF m (simPairUnif q)).map l.zip = sampleNoncesUnif q l := by
  intro m
  induction m with
  | zero =>
    intro l hl
    have h0 : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst h0
    simp [replicatePMF, sampleNoncesUnif]
  | succ m ih =>
    intro l hl
    cases l with
    | nil => simp [pmf_map_eq_bind, sampleNoncesUnif]
    | cons i rest =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hl
      have ih' := ih rest hl
      rw [pmf_map_eq_bind] at ih'
      simp only [replicatePMF, sampleNoncesUnif, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind,
        List.zip_cons_cons]
      conv_lhs =>
        arg 1
        rw [simPairUnif]
        simp only [pmf_map_eq_bind]
      simp only [PMF.bind_bind, PMF.pure_bind]
      congr 1; funext u
      congr 1; funext e
      rw [← ih']
      simp [PMF.bind_bind]

private noncomputable def simBundleUnif (d : F.Desc) (parties width : ℕ) : PMF FROSTSimBundle :=
  (PMF.uniformOfFintype (BitString width)).bind fun cSim =>
    (replicatePMF parties (simPairUnif (F.order d))).map fun pairs => (List.ofFn cSim, pairs)

private lemma closeTo_frostSampleSimBundle (n : ℕ) (d : F.Desc) (parties width : ℕ) :
    CloseTo (ProbComp.eval (F.frostSampleSimBundle n d parties width))
      (F.simBundleUnif d parties width) ((2 * parties : ℕ) / 2 ^ n : ℝ≥0) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hExp : CloseTo ((ProbComp.eval (F.sampleExp n d)).map fun k => k % F.order d)
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val) ((1 / 2 ^ n : ℝ≥0)) := by
    have h0 := (closeTo_sampleExp_zmod F n d).map ZMod.val
    simpa only [PMF.map_comp, Function.comp_def, ZMod.val_natCast] using h0
  have hPair : CloseTo (do
        let u ← ProbComp.eval (F.sampleExp n d)
        let e ← ProbComp.eval (F.sampleExp n d)
        PMF.pure (u % F.order d, e % F.order d))
      (simPairUnif (F.order d)) (((2 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have h1 := CloseTo.bind hExp fun u _ => hExp.map fun e => (u, e)
    convert h1 using 1
    · simp [pmf_map_eq_bind, PMF.bind_bind]
    · simp [simPairUnif, pmf_map_eq_bind, PMF.bind_bind]
    · rw [← ENNReal.coe_add]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by ring)
  have hRep : ∀ cSim : BitString width, CloseTo
      ((replicatePMF parties (do
        let u ← ProbComp.eval (F.sampleExp n d)
        let e ← ProbComp.eval (F.sampleExp n d)
        PMF.pure (u % F.order d, e % F.order d))).map fun pairs => (List.ofFn cSim, pairs))
      ((replicatePMF parties (simPairUnif (F.order d))).map fun pairs => (List.ofFn cSim, pairs))
      (((parties : ℝ≥0) * ((2 : ℝ≥0) / 2 ^ n) : ℝ≥0) : ℝ≥0∞) := fun cSim => by
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using
      (closeTo_replicatePMF hPair parties).map fun pairs => (List.ofFn cSim, pairs)
  have hUnif : ProbComp.eval (BitString.sampleList width) =
      (PMF.uniformOfFintype (BitString width)).map List.ofFn := by
    rw [BitString.eval_sampleList, BitString.uniformList]
  have hTop : CloseTo
      ((ProbComp.eval (BitString.sampleList width)).bind fun cBits =>
        (replicatePMF parties (do
          let u ← ProbComp.eval (F.sampleExp n d)
          let e ← ProbComp.eval (F.sampleExp n d)
          PMF.pure (u % F.order d, e % F.order d))).map fun pairs => (cBits, pairs))
      (F.simBundleUnif d parties width)
      (((parties : ℝ≥0) * ((2 : ℝ≥0) / 2 ^ n) : ℝ≥0) : ℝ≥0∞) := by
    rw [hUnif]
    unfold simBundleUnif
    rw [pmf_map_eq_bind, PMF.bind_bind]
    simp only [PMF.pure_bind]
    exact (CloseTo.bind (CloseTo.refl (PMF.uniformOfFintype (BitString width)))
      fun cSim _ => hRep cSim).mono (by simp)
  convert hTop using 1
  · simp [frostSampleSimBundle, ProbComp.eval_bind, eval_replicate_eq_replicatePMF, pmf_map_eq_bind]
  · exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)

private noncomputable def frostSimPreSignStep
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) (parties threshold width : ℕ)
    (pk : List Bool) (vks : List (List Bool)) (corrupt : List ℕ)
    (simBank : List FROSTSimBundle) (reqWord : List Bool)
    (st : List (List Bool × BitString width) × List (List Bool) × ℕ) :
    PMF (List Bool × List (List Bool × BitString width) × List (List Bool) × ℕ) :=
  let req := decFROSTSignReq.decode reqWord
  if frostQuorumValid parties threshold req.1 &&
      F.frostCorruptCommitsValid isElem d corrupt req.1 req.2.2 then
    match simBank[st.2.2]? with
    | none =>
      PMF.pure (encSilentOption (encList encFROSTShareReply) none, st)
    | some bundle =>
      let cSim : BitString width := fun i => bundle.1.getD i false
      let honest := req.1.filter fun i => !corrupt.contains i
      let simNonces := honest.zip bundle.2
      (PMF.map Prod.fst
        (F.frostSimUnifTail isElem d width pk vks corrupt req cSim simNonces st.1)).map
        fun (ans, ro') => (ans, ro', req.2.1 :: st.2.1, st.2.2 + 1)
  else
    PMF.pure (encSilentOption (encList encFROSTShareReply) none, st)

private noncomputable def frostSimPreHandler
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) (parties threshold width : ℕ)
    (pk : List Bool) (vks : List (List Bool)) (corrupt : List ℕ)
    (simBank : List FROSTSimBundle) :
    Bool × List Bool →
      StateT (List (List Bool × BitString width) × List (List Bool) × ℕ) PMF (List Bool)
  | (false, reqWord), st =>
    F.frostSimPreSignStep isElem d parties threshold width pk vks corrupt simBank reqWord st
  | (true, w), st =>
    PMF.map (fun (ans, ro') => (ans, ro', st.2.1, st.2.2)) (frostLazyROM width ((), w) st.1)

private lemma replicatePMF_succ_snoc {α : Type} (k : ℕ) (μ : PMF α) :
    replicatePMF (k + 1) μ =
      (replicatePMF k μ).bind fun xs => μ.map fun x => xs ++ [x] := by
  induction k with
  | zero => simp [replicatePMF, pmf_map_eq_bind]
  | succ k ih =>
    change μ.bind (fun x => (replicatePMF (k + 1) μ).map fun xs => x :: xs) =
      (μ.bind fun x => (replicatePMF k μ).map fun xs => x :: xs).bind
        fun xs => μ.map fun x => xs ++ [x]
    conv_lhs =>
      arg 2
      ext x
      rw [ih]
    simp [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]

private lemma run_interpret_liftBind {ι σ α : Type} {spec : ι → Type}
    (h : (q : ι) → StateT σ PMF (spec q)) (q : ι)
    (cont : spec q → OracleComp spec α) (s : σ) :
    (OracleComp.interpret h (PFunctor.FreeM.liftBind q cont)).run s =
      (h q s).bind fun x => (OracleComp.interpret h (cont x.1)).run x.2 := rfl

private lemma run_interpret_query_bind {ι σ α : Type} {spec : ι → Type}
    (h : (q : ι) → StateT σ PMF (spec q)) (q : ι)
    (cont : spec q → OracleComp spec α) (s : σ) :
    (OracleComp.interpret h (OracleComp.query q >>= cont)).run s =
      (h q s).bind fun x => (OracleComp.interpret h (cont x.1)).run x.2 := by
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
  rfl

private lemma frostSimPreHandler_append_extra
    {isElem : F.Desc × List Bool → Bool} {d : F.Desc} {parties threshold width : ℕ}
    {pk : List Bool} {vks : List (List Bool)} {corrupt : List ℕ} :
    ∀ {α : Type} {B : ℕ} {p : OracleComp (fun _ : Bool × List Bool => List Bool) α},
      OracleComp.IsCostBounded (fun _ => 1) p B →
      ∀ (bank extra : List FROSTSimBundle) (ro : List (List Bool × BitString width))
        (msgs : List (List Bool)) (idx : ℕ),
        idx + B ≤ bank.length →
        (OracleComp.interpret
          (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt (bank ++ extra))
          p).run (ro, msgs, idx) =
        (OracleComp.interpret
          (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt bank)
          p).run (ro, msgs, idx) := by
  intro α B p hp
  induction hp with
  | pure a n =>
    intro bank extra ro msgs idx _
    simp [OracleComp.interpret_pure, StateT.run_pure]
  | liftBind q cont n hcont ih =>
    intro bank extra ro msgs idx hlen
    rcases q with ⟨op, word⟩
    by_cases hop : op = true
    · subst hop
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      change ((F.frostSimPreHandler isElem d parties threshold width pk vks corrupt (bank ++ extra)
          (true, word) (ro, msgs, idx)).bind fun x => _) =
        ((F.frostSimPreHandler isElem d parties threshold width pk vks corrupt bank
          (true, word) (ro, msgs, idx)).bind fun x => _)
      simp only [frostSimPreHandler, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
      congr 1; funext ⟨ans, ro'⟩
      exact ih ans bank extra ro' msgs idx (by omega)
    · have hfalse : op = false := Bool.eq_false_iff.mpr hop
      subst hfalse
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      change ((F.frostSimPreHandler isElem d parties threshold width pk vks corrupt (bank ++ extra)
          (false, word) (ro, msgs, idx)).bind fun x => _) =
        ((F.frostSimPreHandler isElem d parties threshold width pk vks corrupt bank
          (false, word) (ro, msgs, idx)).bind fun x => _)
      simp only [frostSimPreHandler, frostSimPreSignStep]
      split_ifs with hval
      · have hlt : idx < bank.length := by omega
        rw [List.getElem?_append_left hlt]
        rcases bank[idx]? with _ | bundle
        · simp [PMF.pure_bind, ih _ bank extra ro msgs idx (by omega)]
        · simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
          congr 1; funext ⟨⟨ans, ro'⟩, _⟩
          exact ih ans bank extra ro' ((decFROSTSignReq.decode word).2.1 :: msgs) (idx + 1)
            (by omega)
      · simp only [PMF.pure_bind]
        exact ih _ bank extra ro msgs idx (by omega)

private lemma frostSimPreHandler_prefix_irrel
    {isElem : F.Desc × List Bool → Bool} {d : F.Desc} {parties threshold width : ℕ}
    {pk : List Bool} {vks : List (List Bool)} {corrupt : List ℕ} :
    ∀ {α : Type} (p : OracleComp (fun _ : Bool × List Bool => List Bool) α)
      (pref₁ pref₂ bank : List FROSTSimBundle) (ro : List (List Bool × BitString width))
      (msgs : List (List Bool)) (off : ℕ),
      pref₁.length = pref₂.length →
      (OracleComp.interpret
        (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt (pref₁ ++ bank))
        p).run (ro, msgs, pref₁.length + off) =
      (OracleComp.interpret
        (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt (pref₂ ++ bank))
        p).run (ro, msgs, pref₂.length + off) := by
  intro α p
  induction p with
  | pure a =>
    intro pref₁ pref₂ bank ro msgs off hlen
    simp [OracleComp.interpret_pure, StateT.run_pure, hlen]
  | liftBind q cont ih =>
    intro pref₁ pref₂ bank ro msgs off hlen
    rcases q with ⟨op, word⟩
    by_cases hop : op = true
    · subst hop
      rw [run_interpret_liftBind, run_interpret_liftBind]
      simp only [frostSimPreHandler, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
      rw [hlen]
      congr 1; funext ⟨ans, ro'⟩
      have hih := ih ans pref₁ pref₂ bank ro' msgs off hlen
      rw [hlen] at hih
      exact hih
    · have hfalse : op = false := Bool.eq_false_iff.mpr hop
      subst hfalse
      rw [run_interpret_liftBind, run_interpret_liftBind]
      simp only [frostSimPreHandler, frostSimPreSignStep]
      have hge1 : (pref₁ ++ bank)[pref₁.length + off]? = bank[off]? := by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      have hge2 : (pref₂ ++ bank)[pref₂.length + off]? = bank[off]? := by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rw [hge1, hge2]
      split_ifs with hval
      · rcases bank[off]? with _ | bundle
        · simp only [PMF.pure_bind]
          exact ih (encSilentOption (encList encFROSTShareReply) none)
            pref₁ pref₂ bank ro msgs off hlen
        · simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
          rw [hlen]
          congr 1; funext y
          have hih := ih y.1.1 pref₁ pref₂ bank y.1.2
            ((decFROSTSignReq.decode word).2.1 :: msgs) (off + 1) hlen
          rw [hlen] at hih
          simpa only [Nat.add_assoc] using hih
      · simp only [PMF.pure_bind]
        exact ih (encSilentOption (encList encFROSTShareReply) none)
          pref₁ pref₂ bank ro msgs off hlen

private lemma interpret_frostSimUnifHandler_sign_eq
    {isElem : F.Desc × List Bool → Bool} {d : F.Desc} {parties threshold width : ℕ}
    {pk : List Bool} {vks : List (List Bool)} {corrupt : List ℕ}
    {γ : Type} (reqWord : List Bool) (ro : List (List Bool × BitString width))
    (msgs : List (List Bool)) (pref : List FROSTSimBundle)
    {k : List Bool × List (List Bool × BitString width) × List (List Bool) → PMF γ}
    (hq : frostQuorumValid parties threshold (decFROSTSignReq.decode reqWord).1 = true)
    (hcc : F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode reqWord).1
      (decFROSTSignReq.decode reqWord).2.2 = true) :
    ((F.simBundleUnif d parties width).bind fun bundle =>
      (F.frostSimPreSignStep isElem d parties threshold width pk vks corrupt
        (pref ++ [bundle]) reqWord (ro, msgs, pref.length)).bind fun x =>
          k (x.1, x.2.1, x.2.2.1)) =
      (F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt
        (false, reqWord) (ro, msgs)).bind k := by
  let req := decFROSTSignReq.decode reqWord
  have hhon : (req.1.filter fun i => !corrupt.contains i).length ≤ parties :=
    (List.length_filter_le _ _).trans ((frostQuorumValid_iff _ _ _).mp hq |>.2.2.2)
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hzip := replicatePMF_map_zip_eq_sampleNoncesUnif (F.order d) parties
    (req.1.filter fun i => !corrupt.contains i) hhon
  have hget : ∀ pairs : List (ℕ × ℕ), ∀ cSim : BitString width,
      (pref ++ [(List.ofFn cSim, pairs)])[pref.length]? = some (List.ofFn cSim, pairs) :=
    fun _ _ => by simp
  simp only [frostSimPreSignStep, hq, hcc, Bool.and_self, ↓reduceIte, frostSimUnifHandler,
    frostSimUnifSignStep, simBundleUnif, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
  congr 1; funext cSim
  have hfun : (fun i : Fin width => (List.ofFn cSim).getD (i : ℕ) false) = cSim := by
    funext i; simp
  simp_rw [hget, hfun]
  dsimp only [req] at hzip
  rw [← hzip]
  simp [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]

private lemma interpret_frostSimUnifHandler_step_ro
    {isElem : F.Desc × List Bool → Bool} {d : F.Desc} {parties threshold width : ℕ}
    {pk : List Bool} {vks : List (List Bool)} {corrupt : List ℕ}
    {α : Type} {n : ℕ} (word : List Bool)
    (cont : List Bool → OracleComp (fun _ : Bool × List Bool => List Bool) α)
    (hcont : ∀ a, OracleComp.IsCostBounded (fun _ => 1) (cont a) n)
    (ro : List (List Bool × BitString width)) (msgs : List (List Bool))
    (pref : List FROSTSimBundle)
    (ih : ∀ a ro' msgs' pref',
      (OracleComp.interpret
        (F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt)
        (cont a)).run (ro', msgs') =
      (replicatePMF n (F.simBundleUnif d parties width)).bind fun tail =>
        ((OracleComp.interpret
          (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt (pref' ++ tail))
          (cont a)).run (ro', msgs', pref'.length)).map (fun x => (x.1, x.2.1, x.2.2.1))) :
    (OracleComp.interpret (F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt)
      (OracleComp.query (true, word) >>= cont)).run (ro, msgs) =
    (replicatePMF (n + 1) (F.simBundleUnif d parties width)).bind fun tail =>
      ((OracleComp.interpret
        (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt (pref ++ tail))
        (OracleComp.query (true, word) >>= cont)).run (ro, msgs, pref.length)).map
        (fun x => (x.1, x.2.1, x.2.2.1)) := by
  rw [replicatePMF_succ_snoc]
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
  change ((F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt
      (true, word) (ro, msgs)).bind fun p => _) = _
  simp only [frostSimUnifHandler, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
  have hL :
      (frostLazyROM width ((), word) ro).bind (fun y =>
        (OracleComp.interpret
          (F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt)
          (cont y.1)).run (y.2, msgs)) =
      (replicatePMF n (F.simBundleUnif d parties width)).bind (fun tail =>
        (frostLazyROM width ((), word) ro).bind fun y =>
          ((OracleComp.interpret
              (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt
                (pref ++ tail)) (cont y.1)).run (y.2, msgs, pref.length)).bind
            fun x => PMF.pure (x.1, x.2.1, x.2.2.1)) := by
    trans (frostLazyROM width ((), word) ro).bind fun y =>
      (replicatePMF n (F.simBundleUnif d parties width)).bind fun tail =>
        ((OracleComp.interpret
            (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt (pref ++ tail))
            (cont y.1)).run (y.2, msgs, pref.length)).map
          (fun x => (x.1, x.2.1, x.2.2.1))
    · congr 1; funext ⟨ans, ro'⟩; exact ih ans ro' msgs pref
    · rw [PMF.bind_comm]; simp [pmf_map_eq_bind]
  rw [hL]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tail htail => ?_
  have htail_len := length_eq_of_mem_replicatePMF htail
  symm
  calc (F.simBundleUnif d parties width).bind (fun extra =>
        ((F.frostSimPreHandler isElem d parties threshold width pk vks corrupt
            (pref ++ (tail ++ [extra])) (true, word) (ro, msgs, pref.length)).bind fun p =>
          (OracleComp.interpret
              (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt
                (pref ++ (tail ++ [extra]))) (cont p.1)).run p.2).bind
            fun x => PMF.pure (x.1, x.2.1, x.2.2.1))
      = (F.simBundleUnif d parties width).bind (fun _ =>
          (frostLazyROM width ((), word) ro).bind fun y =>
            ((OracleComp.interpret
                (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt
                  (pref ++ tail)) (cont y.1)).run (y.2, msgs, pref.length)).bind
              fun x => PMF.pure (x.1, x.2.1, x.2.2.1)) := by
          congr 1; funext extra
          simp only [frostSimPreHandler, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind,
            ← List.append_assoc]
          congr 1; funext ⟨ans, ro'⟩
          rw [F.frostSimPreHandler_append_extra (hcont ans) (pref ++ tail) [extra] ro' msgs
            pref.length (by simp [htail_len])]
    _ = _ := by rw [PMF.bind_const]

private lemma interpret_frostSimUnifHandler_step_signInvalid
    {isElem : F.Desc × List Bool → Bool} {d : F.Desc} {parties threshold width : ℕ}
    {pk : List Bool} {vks : List (List Bool)} {corrupt : List ℕ}
    {α : Type} {n : ℕ} (word : List Bool)
    (cont : List Bool → OracleComp (fun _ : Bool × List Bool => List Bool) α)
    (hcont : ∀ a, OracleComp.IsCostBounded (fun _ => 1) (cont a) n)
    (hval : (frostQuorumValid parties threshold (decFROSTSignReq.decode word).1 &&
      F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode word).1
        (decFROSTSignReq.decode word).2.2) = false)
    (ro : List (List Bool × BitString width)) (msgs : List (List Bool))
    (pref : List FROSTSimBundle)
    (ih : ∀ a ro' msgs' pref',
      (OracleComp.interpret
        (F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt)
        (cont a)).run (ro', msgs') =
      (replicatePMF n (F.simBundleUnif d parties width)).bind fun tail =>
        ((OracleComp.interpret
          (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt (pref' ++ tail))
          (cont a)).run (ro', msgs', pref'.length)).map (fun x => (x.1, x.2.1, x.2.2.1))) :
    (OracleComp.interpret (F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt)
      (OracleComp.query (false, word) >>= cont)).run (ro, msgs) =
    (replicatePMF (n + 1) (F.simBundleUnif d parties width)).bind fun tail =>
      ((OracleComp.interpret
        (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt (pref ++ tail))
        (OracleComp.query (false, word) >>= cont)).run (ro, msgs, pref.length)).map
        (fun x => (x.1, x.2.1, x.2.2.1)) := by
  rw [replicatePMF_succ_snoc]
  let ans0 := encSilentOption (encList encFROSTShareReply) none
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
  have hL : F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt
      (false, word) (ro, msgs) = PMF.pure (ans0, ro, msgs) := by
    simp [frostSimUnifHandler, frostSimUnifSignStep, hval, pmf_map_eq_bind, ans0]
  have hR : ∀ bank : List FROSTSimBundle,
      F.frostSimPreHandler isElem d parties threshold width pk vks corrupt bank
        (false, word) (ro, msgs, pref.length) = PMF.pure (ans0, ro, msgs, pref.length) := by
    intro bank
    simp [frostSimPreHandler, frostSimPreSignStep, hval, ans0]
  change ((F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt
      (false, word) (ro, msgs)).bind fun p => _) = _
  rw [hL, PMF.pure_bind, ih ans0 ro msgs pref]
  simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tail htail => ?_
  have htail_len := length_eq_of_mem_replicatePMF htail
  symm
  calc (F.simBundleUnif d parties width).bind (fun extra =>
        ((F.frostSimPreHandler isElem d parties threshold width pk vks corrupt
            (pref ++ (tail ++ [extra])) (false, word) (ro, msgs, pref.length)).bind fun p =>
          (OracleComp.interpret
            (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt
              (pref ++ (tail ++ [extra]))) (cont p.1)).run p.2).bind
          fun x => PMF.pure (x.1, x.2.1, x.2.2.1))
      = (F.simBundleUnif d parties width).bind (fun extra =>
          ((OracleComp.interpret
            (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt
              ((pref ++ tail) ++ [extra])) (cont ans0)).run (ro, msgs, pref.length)).bind
            fun x => PMF.pure (x.1, x.2.1, x.2.2.1)) := by
          congr 1; funext extra
          rw [hR, PMF.pure_bind, ← List.append_assoc]
    _ = (F.simBundleUnif d parties width).bind (fun _ =>
          ((OracleComp.interpret
            (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt
              (pref ++ tail)) (cont ans0)).run (ro, msgs, pref.length)).bind
            fun x => PMF.pure (x.1, x.2.1, x.2.2.1)) := by
          congr 1; funext extra
          rw [F.frostSimPreHandler_append_extra (hcont ans0) (pref ++ tail) [extra] ro msgs
            pref.length (by simp [htail_len])]
    _ = _ := by rw [PMF.bind_const]

private lemma interpret_frostSimUnifHandler_step_signValid
    {isElem : F.Desc × List Bool → Bool} {d : F.Desc} {parties threshold width : ℕ}
    {pk : List Bool} {vks : List (List Bool)} {corrupt : List ℕ}
    {α : Type} {n : ℕ} (word : List Bool)
    (cont : List Bool → OracleComp (fun _ : Bool × List Bool => List Bool) α)
    (hq : frostQuorumValid parties threshold (decFROSTSignReq.decode word).1 = true)
    (hcc : F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode word).1
      (decFROSTSignReq.decode word).2.2 = true)
    (ro : List (List Bool × BitString width)) (msgs : List (List Bool))
    (pref : List FROSTSimBundle)
    (ih : ∀ a ro' msgs' pref',
      (OracleComp.interpret
        (F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt)
        (cont a)).run (ro', msgs') =
      (replicatePMF n (F.simBundleUnif d parties width)).bind fun tail =>
        ((OracleComp.interpret
          (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt (pref' ++ tail))
          (cont a)).run (ro', msgs', pref'.length)).map (fun x => (x.1, x.2.1, x.2.2.1))) :
    (OracleComp.interpret (F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt)
      (OracleComp.query (false, word) >>= cont)).run (ro, msgs) =
    (replicatePMF (n + 1) (F.simBundleUnif d parties width)).bind fun tail =>
      ((OracleComp.interpret
        (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt (pref ++ tail))
        (OracleComp.query (false, word) >>= cont)).run (ro, msgs, pref.length)).map
        (fun x => (x.1, x.2.1, x.2.2.1)) := by
  let defB : FROSTSimBundle := ([], [])
  let contFn : List Bool × List (List Bool × BitString width) × List (List Bool) →
      PMF (α × List (List Bool × BitString width) × List (List Bool)) := fun y =>
    (replicatePMF n (F.simBundleUnif d parties width)).bind fun tail =>
      ((OracleComp.interpret
        (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt
          ((pref ++ [defB]) ++ tail))
        (cont y.1)).run (y.2.1, y.2.2, (pref ++ [defB]).length)).map
        (fun x => (x.1, x.2.1, x.2.2.1))
  have h1 :
      (OracleComp.interpret (F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt)
        (OracleComp.query (false, word) >>= cont)).run (ro, msgs) =
      (F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt
        (false, word) (ro, msgs)).bind contFn := by
    rw [run_interpret_query_bind]
    congr 1; funext ⟨ans, ro', msgs'⟩
    exact ih ans ro' msgs' (pref ++ [defB])
  rw [h1, ← F.interpret_frostSimUnifHandler_sign_eq word ro msgs pref hq hcc]
  simp only [replicatePMF, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
  congr 1; funext bundle
  rw [PMF.bind_comm]
  congr 1; funext tail
  rw [run_interpret_query_bind]
  simp only [frostSimPreHandler, frostSimPreSignStep, hq, hcc, Bool.and_self, ↓reduceIte]
  have hget1 : (pref ++ [bundle])[pref.length]? = some bundle := by simp
  have hget2 : (pref ++ bundle :: tail)[pref.length]? = some bundle := by simp
  rw [hget1, hget2]
  dsimp only
  simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
  congr 1; funext y
  congr 1
  simpa only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
    List.length_singleton, Nat.add_zero] using
    F.frostSimPreHandler_prefix_irrel (cont y.1.1) (pref ++ [defB]) (pref ++ [bundle])
      tail y.1.2 ((decFROSTSignReq.decode word).2.1 :: msgs) 0 (by simp)

private theorem interpret_frostSimUnifHandler_eq_pre
    {isElem : F.Desc × List Bool → Bool} {d : F.Desc} {parties threshold width : ℕ}
    {pk : List Bool} {vks : List (List Bool)} {corrupt : List ℕ}
    {α : Type} {B : ℕ} {p : OracleComp (fun _ : Bool × List Bool => List Bool) α}
    (hq : OracleComp.IsCostBounded (fun _ => 1) p B)
    (ro : List (List Bool × BitString width)) (msgs : List (List Bool))
    (pref : List FROSTSimBundle) :
    (OracleComp.interpret (F.frostSimUnifHandler isElem d parties threshold width pk vks corrupt)
      p).run (ro, msgs) =
    (replicatePMF B (F.simBundleUnif d parties width)).bind fun tail =>
      ((OracleComp.interpret
        (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt (pref ++ tail))
        p).run (ro, msgs, pref.length)).map (fun x => (x.1, x.2.1, x.2.2.1)) := by
  induction hq generalizing ro msgs pref with
  | pure a n =>
    simp [OracleComp.interpret_pure, StateT.run_pure, pmf_map_eq_bind]
  | liftBind q cont n hcont ih =>
    rcases q with ⟨op, word⟩
    by_cases hop : op = true
    · subst hop; exact F.interpret_frostSimUnifHandler_step_ro word cont hcont ro msgs pref ih
    · simp only [Bool.eq_false_iff.mpr hop]
      by_cases hval : (frostQuorumValid parties threshold (decFROSTSignReq.decode word).1 &&
          F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode word).1
            (decFROSTSignReq.decode word).2.2) = true
      · obtain ⟨hqv, hccv⟩ := Bool.and_eq_true_iff.mp hval
        exact F.interpret_frostSimUnifHandler_step_signValid word cont hqv hccv ro msgs pref ih
      · exact F.interpret_frostSimUnifHandler_step_signInvalid word cont hcont
          (Bool.eq_false_iff.mpr hval) ro msgs pref ih

private lemma interpret_sumHandler_lift_word {m : Type → Type} [Monad m] [LawfulMonad m]
    {α State : Type} (l : (n : ℕ) → StateT State m (Fin (n + 1)))
    (handler : Bool × List Bool → StateT State m (List Bool))
    (p : OracleComp (fun _ : Bool × List Bool => List Bool) α) :
    OracleComp.interpret (OracleComp.sumHandler l handler)
        (OracleComp.interpret (fun q => (ProbOracleComp.query q : WordOracleComp Bool (List Bool)))
          p) =
      OracleComp.interpret handler p := by
  rw [OracleComp.interpret_interpret]
  refine congrArg (fun h => OracleComp.interpret h p) (funext fun q => ?_)
  simp [ProbOracleComp.query, OracleComp.sumHandler]

private lemma list_ofFn_getD_eq {n : ℕ} (l : List Bool) (hl : l.length = n) :
    List.ofFn (fun i : Fin n => l.getD i false) = l := by
  refine List.ext_getElem (by simp [hl]) fun i hi _ => ?_
  simp only [List.length_ofFn] at hi
  rw [List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

private abbrev FROSTForkOracleState (width : ℕ) :=
  List (List Bool × BitString width × (Bool × ℕ)) × List (List Bool) × ℕ × ℕ

private def frostOracleROStep (width : ℕ) (w : List Bool)
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (nextIdx : ℕ) :
    OracleComp (fun _ : List Bool => BitString width)
      (List Bool × List (List Bool × BitString width × (Bool × ℕ)) × ℕ) :=
  match ro.lookup w with
  | some p => pure (List.ofFn p.1, ro, nextIdx)
  | none => do
    let c ← OracleComp.query w
    pure (List.ofFn c, (w, c, (true, nextIdx)) :: ro, nextIdx + 1)

private def frostOracleBindFoldAux (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (width : ℕ)
    (acc : List (List Bool) × List (List Bool × BitString width × (Bool × ℕ)) × ℕ)
    (quorum : List ℕ) :
    OracleComp (fun _ : List Bool => BitString width)
      (List (List Bool) × List (List Bool × BitString width × (Bool × ℕ)) × ℕ) :=
  quorum.foldlM (fun a i => do
    let step ← frostOracleROStep width (F.frostBindPayload d pk i msg commitsB) a.2.1 a.2.2
    pure (step.1 :: a.1, step.2)) acc

private def frostOracleBindFold (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (width : ℕ)
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (nextIdx : ℕ)
    (quorum : List ℕ) :
    OracleComp (fun _ : List Bool => BitString width)
      (List (List Bool) × List (List Bool × BitString width × (Bool × ℕ)) × ℕ) := do
  let res ← F.frostOracleBindFoldAux d pk msg commitsB width ([], ro, nextIdx) quorum
  pure (res.1.reverse, res.2)

private def frostForkOracleStep (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) (simBank : List FROSTSimBundle) :
    Bool × List Bool →
      StateT (FROSTForkOracleState width) (OracleComp (fun _ : List Bool => BitString width))
        (List Bool)
  | (true, w), (ro, msgs, nextIdx, simIdx) => do
    let res ← frostOracleROStep width w ro nextIdx
    pure (res.1, (res.2.1, msgs, res.2.2, simIdx))
  | (false, reqWord), (ro, msgs, nextIdx, simIdx) =>
    let req := decFROSTSignReq.decode reqWord
    if frostQuorumValid parties threshold req.1 &&
        F.frostCorruptCommitsValid isElem d corrupt req.1 req.2.2 then
      match simBank[simIdx]? with
      | none => pure (encSilentOption (encList encFROSTShareReply) none,
          (ro, msgs, nextIdx, simIdx))
      | some bundle => do
        let cBits := bundle.1
        let cSim : BitString width := fun i => cBits.getD i false
        let cNat := ofBits cBits
        let honest := req.1.filter fun i => !corrupt.contains i
        let honestNonces := honest.zip bundle.2
        let commitsB := F.frostSimCommitsB d req.1 corrupt vks req.2.2 honestNonces cNat
        let bindRes ← F.frostOracleBindFold d pk req.2.1 commitsB width ro nextIdx req.1
        let rhoNats := bindRes.1.map ofBits
        let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
        let sigPt := F.frostSigPayload d R pk req.2.1
        let ro'' := if (bindRes.2.1.lookup sigPt).isSome then bindRes.2.1
          else (sigPt, cSim, (false, simIdx)) :: bindRes.2.1
        let replies := F.frostSimReplies d corrupt commitsB honestNonces rhoNats
        pure (encSilentOption (encList encFROSTShareReply) (some replies),
          (ro'', req.2.1 :: msgs, bindRes.2.2, simIdx + 1))
    else
      pure (encSilentOption (encList encFROSTShareReply) none, (ro, msgs, nextIdx, simIdx))

private def frostForkOracleFinal (d : F.Desc) (pk : List Bool) {width : ℕ}
    (out : List Bool × FROSTForkOracleState width) :
    OracleComp (fun _ : List Bool => BitString width) (Option ℕ × (List Bool × List Bool)) :=
  let resWord := (Decoder.bits.pair Decoder.bits).decode out.1
  let msg := resWord.1
  let tz := (Decoder.bits.pair Decoder.bits).decode resWord.2
  let state := out.2
  if state.2.1.contains msg then pure (none, ([], []))
  else
    let sigPt := F.frostSigPayload d tz.1 pk msg
    match state.1.lookup sigPt with
    | some p =>
      let chBits := List.ofFn p.1
      if p.2.1 && F.encodeSchnorrVerify d pk tz.1 chBits tz.2 then
        pure (some p.2.2, (chBits, tz.2))
      else
        pure (none, ([], []))
    | none => do
      let c ← OracleComp.query sigPt
      let chBits := List.ofFn c
      if F.encodeSchnorrVerify d pk tz.1 chBits tz.2 then
        pure (some state.2.2.1, (chBits, tz.2))
      else
        pure (none, ([], []))

private def frostForkOracleProg (isElem : F.Desc × List Bool → Bool)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg : ℕ) (static : FROSTForkStatic F) (n : ℕ) (forgeIn : List Bool) (budget : ℕ)
    (s : BitString budget × List FROSTSimBundle) :
    OracleComp (fun _ : List Bool => BitString static.2.2.2.1)
      (Option ℕ × (List Bool × List Bool)) :=
  let (d, parties, threshold, width, pk, vks, corrupt) := static
  let inp := (encProd encUnary encBits) (n, forgeIn)
  let coins := (List.ofFn s.1).take (c * (inp.length + 1) ^ deg)
  do
    let out ← (OracleComp.interpret
      (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt s.2)
      (machine.runCoins (fun op word => OracleComp.query (op, word)) coins inp)).run
      ([], [], 0, 0)
    F.frostForkOracleFinal d pk out

private lemma isQueryBounded_frostOracleROStep (width : ℕ) (w : List Bool)
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (nextIdx : ℕ) :
    (frostOracleROStep width w ro nextIdx).IsQueryBounded 1 := by
  dsimp only [frostOracleROStep]
  cases ro.lookup w with
  | some _ => exact OracleComp.IsCostBounded.pure _ _
  | none =>
    exact OracleComp.IsCostBounded.liftBind w _ 0 fun _ => OracleComp.IsCostBounded.pure _ _

private lemma isQueryBounded_frostOracleBindFoldAux (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (width : ℕ) (quorum : List ℕ) :
    ∀ acc : List (List Bool) × List (List Bool × BitString width × (Bool × ℕ)) × ℕ,
      (F.frostOracleBindFoldAux d pk msg commitsB width acc quorum).IsQueryBounded
        quorum.length := by
  induction quorum with
  | nil =>
    intro acc
    simpa only [frostOracleBindFoldAux, List.foldlM_nil, List.length_nil] using
      OracleComp.IsCostBounded.pure acc 0
  | cons i rest ih =>
    intro acc
    simp only [frostOracleBindFoldAux, List.foldlM_cons, List.length_cons, bind_assoc]
    refine (OracleComp.IsCostBounded.bind
      (isQueryBounded_frostOracleROStep width _ acc.2.1 acc.2.2) fun step =>
      OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.pure _ 0) fun a =>
        ih a).mono ?_
    omega

private lemma isQueryBounded_frostOracleBindFold (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (width : ℕ)
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (nextIdx : ℕ) (quorum : List ℕ) :
    (F.frostOracleBindFold d pk msg commitsB width ro nextIdx quorum).IsQueryBounded
      quorum.length := by
  refine (OracleComp.IsCostBounded.bind
    (F.isQueryBounded_frostOracleBindFoldAux d pk msg commitsB width quorum ([], ro, nextIdx))
    fun res => OracleComp.IsCostBounded.pure _ 0).mono ?_
  omega

private lemma isQueryBounded_frostForkOracleStep (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool)) (corrupt : List ℕ)
    (simBank : List FROSTSimBundle) (q : Bool × List Bool) (st : FROSTForkOracleState width) :
    ((F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank q).run
      st).IsQueryBounded (parties + 1) := by
  rcases q with ⟨op, word⟩
  rcases st with ⟨ro, msgs, nextIdx, simIdx⟩
  cases op with
  | true =>
    refine (OracleComp.IsCostBounded.bind (isQueryBounded_frostOracleROStep width word ro nextIdx)
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
    omega
  | false =>
    dsimp only [StateT.run, frostForkOracleStep]
    by_cases hval : (frostQuorumValid parties threshold (decFROSTSignReq.decode word).1 &&
        F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode word).1
          (decFROSTSignReq.decode word).2.2) = true
    · simp only [hval, ↓reduceIte]
      obtain ⟨hqv, _⟩ := Bool.and_eq_true_iff.mp hval
      have hlen : (decFROSTSignReq.decode word).1.length ≤ parties :=
        ((frostQuorumValid_iff parties threshold _).mp hqv).2.2.2
      cases simBank[simIdx]? with
      | none => exact OracleComp.IsCostBounded.pure _ _
      | some bundle =>
        refine (OracleComp.IsCostBounded.bind
          (F.isQueryBounded_frostOracleBindFold d pk _ _ width ro nextIdx _)
          fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
        omega
    · simp only [hval, Bool.false_eq_true, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ _

private lemma isQueryBounded_frostForkOracleFinal (d : F.Desc) (pk : List Bool) {width : ℕ}
    (out : List Bool × FROSTForkOracleState width) :
    (F.frostForkOracleFinal d pk out).IsQueryBounded 1 := by
  dsimp only [frostForkOracleFinal]
  split_ifs with h1
  · exact OracleComp.IsCostBounded.pure _ _
  · split
    · split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.liftBind _ _ 0 fun _ =>
        by split_ifs <;> exact OracleComp.IsCostBounded.pure _ _

private lemma isCostBounded_scale {ι : Type} {spec : ι → Type} {α : Type}
    (k : ℕ) {p : OracleComp spec α} {B : ℕ}
    (hp : OracleComp.IsCostBounded (fun _ => 1) p B) :
    OracleComp.IsCostBounded (fun _ => k) p (B * k) := by
  induction hp with
  | pure a n => exact OracleComp.IsCostBounded.pure a _
  | liftBind q cont n _ ih =>
    rw [Nat.add_mul, Nat.one_mul]
    exact OracleComp.IsCostBounded.liftBind q cont _ ih

private lemma isQueryBounded_frostForkOracleProg (isElem : F.Desc × List Bool → Bool)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg : ℕ) (static : FROSTForkStatic F) (n : ℕ) (forgeIn : List Bool) (budget : ℕ)
    (s : BitString budget × List FROSTSimBundle) :
    (F.frostForkOracleProg isElem machine c deg static n forgeIn budget s).IsQueryBounded
      (budget * (static.2.1 + 1) + 1) := by
  rcases static with ⟨d, parties, threshold, width, pk, vks, corrupt⟩
  dsimp only [frostForkOracleProg]
  have hrun : OracleComp.IsCostBounded (fun _ => 1)
      (machine.runCoins (fun op word => (OracleComp.query (op, word) :
        OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)))
        ((List.ofFn s.1).take (c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg))
        (encProd encUnary encBits (n, forgeIn))) budget := by
    have h1 := Turing.MultiTapePTM.isCostBounded_runCoins machine
      (fun op word => (OracleComp.query (op, word) :
        OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)))
      1 (fun op word => OracleComp.IsCostBounded.query (cost := fun _ => 1) (op, word))
      ((List.ofFn s.1).take (c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg))
      (encProd encUnary encBits (n, forgeIn))
    exact h1.mono (by simp)
  have hstep : ∀ (q : Bool × List Bool) (st : FROSTForkOracleState width),
      OracleComp.IsCostBounded (fun _ => 1)
        ((F.frostForkOracleStep isElem d parties threshold width pk vks corrupt s.2 q).run st)
        (parties + 1) :=
    F.isQueryBounded_frostForkOracleStep isElem d parties threshold width pk vks corrupt s.2
  exact OracleComp.IsCostBounded.bind
    (OracleComp.IsCostBounded.run_interpret hstep (isCostBounded_scale (parties + 1) hrun)
      ([], [], 0, 0))
    fun out => F.isQueryBounded_frostForkOracleFinal d pk out

private def stripTag {width : ℕ} :
    List (List Bool × BitString width × (Bool × ℕ)) → List (List Bool × BitString width) :=
  List.map fun e => (e.1, e.2.1)

private lemma lookup_stripTag {width : ℕ}
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (k : List Bool) :
    (stripTag ro).lookup k = (ro.lookup k).map Prod.fst := by
  induction ro with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [stripTag, List.map_cons, List.lookup_cons] at ih ⊢
    cases k == a
    · exact ih
    · rfl

private def ROEntryInv (d : F.Desc) (pk : List Bool) (msgs : List (List Bool)) {width : ℕ}
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (nextIdx : ℕ) : Prop :=
  ∀ e ∈ ro, (e.2.2.1 = true → e.2.2.2 < nextIdx) ∧
    (e.2.2.1 = false → ∃ R m, e.1 = F.frostSigPayload d R pk m ∧ m ∈ msgs)

private lemma roEntryInv_cons_true {d : F.Desc} {pk : List Bool} {msgs : List (List Bool)}
    {width : ℕ} {ro : List (List Bool × BitString width × (Bool × ℕ))} {n : ℕ}
    (w : List Bool) (c : BitString width) (h : F.ROEntryInv d pk msgs ro n) :
    F.ROEntryInv d pk msgs ((w, c, (true, n)) :: ro) (n + 1) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he'
  · exact ⟨fun _ => Nat.lt_succ_self n, fun hf => by cases hf⟩
  · exact ⟨fun ht => Nat.lt_succ_of_lt ((h e he').1 ht), (h e he').2⟩

private lemma roEntryInv_cons_false {d : F.Desc} {pk : List Bool} {msgs : List (List Bool)}
    {width : ℕ} {ro : List (List Bool × BitString width × (Bool × ℕ))} {n idx : ℕ}
    (R : List Bool) (m : List Bool) (c : BitString width)
    (h : F.ROEntryInv d pk msgs ro n) :
    F.ROEntryInv d pk (m :: msgs) ((F.frostSigPayload d R pk m, c, (false, idx)) :: ro) n := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he'
  · exact ⟨fun ht => (by cases ht), fun _ => ⟨R, m, rfl, List.mem_cons_self⟩⟩
  · refine ⟨(h e he').1, fun hf => ?_⟩
    obtain ⟨R', m', hpt, hm'⟩ := (h e he').2 hf
    exact ⟨R', m', hpt, List.mem_cons_of_mem m hm'⟩

private lemma run_interpret_countingUniform_bind {α β : Type} {H : Type} [Fintype H] [Nonempty H]
    {Q : Type} (p : OracleComp (fun _ : Q => H) α) (k : α → OracleComp (fun _ : Q => H) β)
    (n : ℕ) :
    (OracleComp.interpret (OracleComp.countingUniform (Query := Q) (H := H)) (p >>= k)).run n =
      ((OracleComp.interpret (OracleComp.countingUniform (Query := Q) (H := H)) p).run n).bind
        fun x =>
          (OracleComp.interpret (OracleComp.countingUniform (Query := Q) (H := H)) (k x.1)).run
            x.2 := by
  simp only [OracleComp.interpret_bind, StateT.run_bind, Probability.PMF.monad_bind_eq_bind]

private lemma run_interpret_countingUniform_pure {α : Type} {H : Type} [Fintype H] [Nonempty H]
    {Q : Type} (a : α) (n : ℕ) :
    (OracleComp.interpret (OracleComp.countingUniform (Query := Q) (H := H)) (pure a)).run n =
      PMF.pure (a, n) := rfl

private lemma run_interpret_countingUniform_query {H : Type} [Fintype H] [Nonempty H]
    {Q : Type} (q : Q) (n : ℕ) :
    (OracleComp.interpret (OracleComp.countingUniform (Query := Q) (H := H))
      (OracleComp.query q)).run n =
      (PMF.uniformOfFintype H).map (·, n + 1) := by
  simp [OracleComp.interpret_query]; rfl

private lemma frostOracleROStep_countingUniform (d : F.Desc) (pk : List Bool)
    (msgs : List (List Bool)) (width : ℕ) (w : List Bool)
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (nextIdx : ℕ)
    (hinv : F.ROEntryInv d pk msgs ro nextIdx) :
    ((OracleComp.interpret OracleComp.countingUniform
        (frostOracleROStep width w ro nextIdx)).run nextIdx).map
        (fun x => (x.1.1, stripTag x.1.2.1)) =
      frostLazyROM width ((), w) (stripTag ro) ∧
    ∀ res c', (res, c') ∈ ((OracleComp.interpret OracleComp.countingUniform
        (frostOracleROStep width w ro nextIdx)).run nextIdx).support →
      res.2.2 = c' ∧ c' ≤ nextIdx + 1 ∧ F.ROEntryInv d pk msgs res.2.1 c' := by
  dsimp only [frostOracleROStep, frostLazyROM]
  rw [lookup_stripTag]
  cases hl : ro.lookup w with
  | some p =>
    refine ⟨by simp [pmf_map_eq_bind], fun res c' hmem => ?_⟩
    simp only [run_interpret_countingUniform_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, hc'⟩
    subst hc'
    exact ⟨rfl, Nat.le_succ _, hinv⟩
  | none =>
    simp only [run_interpret_countingUniform_bind, run_interpret_countingUniform_query,
      run_interpret_countingUniform_pure, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
    refine ⟨rfl, fun res c' hmem => ?_⟩
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨c, _, rfl, rfl⟩
    exact ⟨rfl, le_rfl, F.roEntryInv_cons_true w c hinv⟩

private lemma frostOracleBindFoldAux_cons (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (width : ℕ)
    (acc : List (List Bool)) (ro : List (List Bool × BitString width × (Bool × ℕ))) (nextIdx : ℕ)
    (i : ℕ) (rest : List ℕ) :
    F.frostOracleBindFoldAux d pk msg commitsB width (acc, ro, nextIdx) (i :: rest) = (do
      let step ← frostOracleROStep width (F.frostBindPayload d pk i msg commitsB) ro nextIdx
      F.frostOracleBindFoldAux d pk msg commitsB width (step.1 :: acc, step.2.1, step.2.2)
        rest) := by
  simp only [frostOracleBindFoldAux, List.foldlM_cons, bind_assoc, pure_bind]

private lemma frostOracleBindFoldAux_eq_append (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (width : ℕ) (quorum : List ℕ) :
    ∀ (pref acc : List (List Bool))
      (ro : List (List Bool × BitString width × (Bool × ℕ))) (nextIdx : ℕ),
      F.frostOracleBindFoldAux d pk msg commitsB width (acc ++ pref, ro, nextIdx) quorum =
        (fun r => (r.1 ++ pref, r.2)) <$>
          F.frostOracleBindFoldAux d pk msg commitsB width (acc, ro, nextIdx) quorum := by
  induction quorum with
  | nil =>
    intro pref acc ro nextIdx
    simp [frostOracleBindFoldAux]
  | cons i rest ih =>
    intro pref acc ro nextIdx
    rw [F.frostOracleBindFoldAux_cons, F.frostOracleBindFoldAux_cons, map_bind]
    congr 1; funext ⟨a, ro', n'⟩
    simpa only [← List.cons_append] using ih pref (a :: acc) ro' n'

private lemma roEntryInv_cons_msg {d : F.Desc} {pk m : List Bool} {msgs : List (List Bool)}
    {width : ℕ} {ro : List (List Bool × BitString width × (Bool × ℕ))} {n : ℕ}
    (h : F.ROEntryInv d pk msgs ro n) : F.ROEntryInv d pk (m :: msgs) ro n := fun e he => by
  refine ⟨(h e he).1, fun hf => ?_⟩
  obtain ⟨R', m', hpt, hm'⟩ := (h e he).2 hf
  exact ⟨R', m', hpt, List.mem_cons_of_mem m hm'⟩

private lemma frostOracleBindFold_cons (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (width : ℕ)
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (nextIdx : ℕ)
    (i : ℕ) (rest : List ℕ) :
    F.frostOracleBindFold d pk msg commitsB width ro nextIdx (i :: rest) = (do
      let step ← frostOracleROStep width (F.frostBindPayload d pk i msg commitsB) ro nextIdx
      let tail ← F.frostOracleBindFold d pk msg commitsB width step.2.1 step.2.2 rest
      pure (step.1 :: tail.1, tail.2)) := by
  dsimp only [frostOracleBindFold]
  rw [F.frostOracleBindFoldAux_cons, bind_assoc]
  congr 1; funext ⟨a, ro', n'⟩
  rw [← List.nil_append [a], F.frostOracleBindFoldAux_eq_append]
  simp only [← bind_pure_comp, bind_assoc, pure_bind, List.singleton_append,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append]

private lemma runWith_frostLazyROM_query_take (width : ℕ) (w : List Bool)
    (ro : List (List Bool × BitString width)) :
    ProbOracleComp.runWith (frostLazyROM width)
      (List.take width <$> ProbOracleComp.query ((), w)) ro =
      frostLazyROM width ((), w) ro := by
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  dsimp only [frostLazyROM]
  cases hl : ro.lookup w with
  | some c =>
    simp [pmf_map_eq_bind, List.take_of_length_le (by simp : (List.ofFn c).length ≤ width)]
  | none =>
    simp only [PMF.map_comp, Function.comp_def]
    congr 1; funext c
    simp [List.take_of_length_le (by simp : (List.ofFn c).length ≤ width)]

private lemma frostOracleBindFold_countingUniform_supp (d : F.Desc) (pk msg : List Bool)
    (msgs : List (List Bool)) (commitsB : List (ℕ × FROSTCommitWord)) (width : ℕ)
    (quorum : List ℕ) :
    ∀ (ro : List (List Bool × BitString width × (Bool × ℕ))) (nextIdx : ℕ),
      F.ROEntryInv d pk msgs ro nextIdx →
      ∀ res c', (res, c') ∈ ((OracleComp.interpret OracleComp.countingUniform
          (F.frostOracleBindFold d pk msg commitsB width ro nextIdx quorum)).run nextIdx).support →
        res.2.2 = c' ∧ c' ≤ nextIdx + quorum.length ∧ F.ROEntryInv d pk msgs res.2.1 c' := by
  induction quorum with
  | nil =>
    intro ro nextIdx hinv res c' hmem
    simp only [frostOracleBindFold, frostOracleBindFoldAux, List.foldlM_nil,
      run_interpret_countingUniform_bind, run_interpret_countingUniform_pure, PMF.pure_bind,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨rfl, Nat.le_refl _, hinv⟩
  | cons i rest ih =>
    intro ro nextIdx hinv res c' hmem
    rw [F.frostOracleBindFold_cons] at hmem
    simp_rw [run_interpret_countingUniform_bind] at hmem
    simp only [PMF.mem_support_bind_iff, run_interpret_countingUniform_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨step, cMid⟩, hsmem, ⟨tail, cFin⟩, htmem, hres⟩
    have hstep := F.frostOracleROStep_countingUniform d pk msgs width
      (F.frostBindPayload d pk i msg commitsB) ro nextIdx hinv
    rcases hstep.2 step cMid hsmem with ⟨hsIdx, hle1, hinv1⟩
    rw [hsIdx] at htmem
    rcases ih step.2.1 cMid hinv1 tail cFin htmem with ⟨htIdx, hle2, hinv2⟩
    rcases hres with ⟨rfl, rfl⟩
    exact ⟨htIdx, by simp only [List.length_cons]; omega, hinv2⟩

private lemma frostOracleBindFold_countingUniform (d : F.Desc) (pk msg : List Bool)
    (msgs : List (List Bool)) (commitsB : List (ℕ × FROSTCommitWord)) (width : ℕ)
    (quorum : List ℕ) :
    ∀ (ro : List (List Bool × BitString width × (Bool × ℕ))) (nextIdx : ℕ),
      F.ROEntryInv d pk msgs ro nextIdx →
      ((OracleComp.interpret OracleComp.countingUniform
          (F.frostOracleBindFold d pk msg commitsB width ro nextIdx quorum)).run nextIdx).map
          (fun x => (x.1.1, stripTag x.1.2.1)) =
        ProbOracleComp.runWith (frostLazyROM width) (quorum.mapM fun i =>
          List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk i msg commitsB))
          (stripTag ro) := by
  induction quorum with
  | nil =>
    intro ro nextIdx _
    simp [frostOracleBindFold, frostOracleBindFoldAux, ProbOracleComp.runWith_pure]
  | cons i rest ih =>
    intro ro nextIdx hinv
    have hstep := F.frostOracleROStep_countingUniform d pk msgs width
      (F.frostBindPayload d pk i msg commitsB) ro nextIdx hinv
    rw [F.frostOracleBindFold_cons]
    simp_rw [run_interpret_countingUniform_bind]
    simp only [pmf_map_eq_bind, PMF.bind_bind]
    have hcongr :
        ((OracleComp.interpret OracleComp.countingUniform
            (frostOracleROStep width (F.frostBindPayload d pk i msg commitsB) ro nextIdx)).run
            nextIdx).bind (fun x =>
          ((OracleComp.interpret OracleComp.countingUniform
              (F.frostOracleBindFold d pk msg commitsB width x.1.2.1 x.1.2.2 rest)).run x.2).bind
            fun y =>
            ((OracleComp.interpret OracleComp.countingUniform
                (pure (x.1.1 :: y.1.1, y.1.2) :
                  OracleComp (fun _ : List Bool => BitString width) _)).run
              y.2).bind fun z => PMF.pure (z.1.1, stripTag z.1.2.1)) =
        ((OracleComp.interpret OracleComp.countingUniform
            (frostOracleROStep width (F.frostBindPayload d pk i msg commitsB) ro nextIdx)).run
            nextIdx).bind (fun x =>
          (ProbOracleComp.runWith (frostLazyROM width) (rest.mapM fun j =>
            List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk j msg commitsB))
            (stripTag x.1.2.1)).map fun tail => (x.1.1 :: tail.1, tail.2)) := by
      refine Probability.PMF.bind_congr_on_support _ _ _ fun x hmem => ?_
      rcases hstep.2 x.1 x.2 hmem with ⟨hc, _, hinv'⟩
      have hih := ih x.1.2.1 x.2 hinv'
      rw [pmf_map_eq_bind] at hih
      simp only [run_interpret_countingUniform_pure, PMF.pure_bind]
      rw [hc, pmf_map_eq_bind, ← hih]
      simp only [PMF.bind_bind, PMF.pure_bind]
    rw [hcongr]
    have hstep' :
        ((OracleComp.interpret OracleComp.countingUniform
            (frostOracleROStep width (F.frostBindPayload d pk i msg commitsB) ro nextIdx)).run
            nextIdx).bind (fun x =>
          (ProbOracleComp.runWith (frostLazyROM width) (rest.mapM fun j =>
            List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk j msg commitsB))
            (stripTag x.1.2.1)).map fun tail => (x.1.1 :: tail.1, tail.2)) =
        (((OracleComp.interpret OracleComp.countingUniform
            (frostOracleROStep width (F.frostBindPayload d pk i msg commitsB) ro nextIdx)).run
            nextIdx).map (fun x => (x.1.1, stripTag x.1.2.1))).bind (fun step =>
          (ProbOracleComp.runWith (frostLazyROM width) (rest.mapM fun j =>
            List.take width <$> ProbOracleComp.query ((), F.frostBindPayload d pk j msg commitsB))
            step.2).map fun tail => (step.1 :: tail.1, tail.2)) := by
      simp [pmf_map_eq_bind, PMF.bind_bind]
    rw [hstep', hstep.1, List.mapM_cons, ProbOracleComp.runWith_bind,
      runWith_frostLazyROM_query_take]
    simp [pmf_map_eq_bind, Prod.map]

private lemma frostForkOracleStep_run_true (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool)) (corrupt : List ℕ)
    (simBank : List FROSTSimBundle) (w : List Bool)
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (msgs : List (List Bool))
    (nextIdx simIdx : ℕ) :
    (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank
      (true, w)).run (ro, msgs, nextIdx, simIdx) = (do
      let res ← frostOracleROStep width w ro nextIdx
      pure (res.1, (res.2.1, msgs, res.2.2, simIdx))) := rfl

private lemma frostForkOracleStep_run_false (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool)) (corrupt : List ℕ)
    (simBank : List FROSTSimBundle) (word : List Bool)
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (msgs : List (List Bool))
    (nextIdx simIdx : ℕ) :
    (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank
      (false, word)).run (ro, msgs, nextIdx, simIdx) =
      (let req := decFROSTSignReq.decode word
      if frostQuorumValid parties threshold req.1 &&
          F.frostCorruptCommitsValid isElem d corrupt req.1 req.2.2 then
        match simBank[simIdx]? with
        | none => pure (encSilentOption (encList encFROSTShareReply) none,
            (ro, msgs, nextIdx, simIdx))
        | some bundle => do
          let cBits := bundle.1
          let cSim : BitString width := fun i => cBits.getD i false
          let cNat := ofBits cBits
          let honest := req.1.filter fun i => !corrupt.contains i
          let honestNonces := honest.zip bundle.2
          let commitsB := F.frostSimCommitsB d req.1 corrupt vks req.2.2 honestNonces cNat
          let bindRes ← F.frostOracleBindFold d pk req.2.1 commitsB width ro nextIdx req.1
          let rhoNats := bindRes.1.map ofBits
          let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
          let sigPt := F.frostSigPayload d R pk req.2.1
          let ro'' := if (bindRes.2.1.lookup sigPt).isSome then bindRes.2.1
            else (sigPt, cSim, (false, simIdx)) :: bindRes.2.1
          let replies := F.frostSimReplies d corrupt commitsB honestNonces rhoNats
          pure (encSilentOption (encList encFROSTShareReply) (some replies),
            (ro'', req.2.1 :: msgs, bindRes.2.2, simIdx + 1))
      else
        pure (encSilentOption (encList encFROSTShareReply) none, (ro, msgs, nextIdx, simIdx))) :=
  rfl

private lemma frostForkOracleStep_countingUniform_supp (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) (simBank : List FROSTSimBundle) (q : Bool × List Bool)
    (st : FROSTForkOracleState width) (hinv : F.ROEntryInv d pk st.2.1 st.1 st.2.2.1)
    {res : List Bool × FROSTForkOracleState width} {c' : ℕ}
    (hmem : (res, c') ∈ ((OracleComp.interpret OracleComp.countingUniform
      ((F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank q).run
        st)).run st.2.2.1).support) :
    res.2.2.2.1 = c' ∧ F.ROEntryInv d pk res.2.2.1 res.2.1 c' := by
  rcases q with ⟨op, word⟩
  rcases st with ⟨ro, msgs, nextIdx, simIdx⟩
  cases op with
  | true =>
    have hstep := F.frostOracleROStep_countingUniform d pk msgs width word ro nextIdx hinv
    rw [frostForkOracleStep_run_true, run_interpret_countingUniform_bind] at hmem
    simp only [run_interpret_countingUniform_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨r, c1⟩, hrmem, hres⟩
    rcases hstep.2 r c1 hrmem with ⟨hc1, _, hinv1⟩
    rcases hres with ⟨rfl, rfl⟩
    exact ⟨hc1, hinv1⟩
  | false =>
    rw [frostForkOracleStep_run_false] at hmem
    dsimp only at hmem
    split_ifs at hmem with hv
    · cases hget : simBank[simIdx]? with
      | none =>
        rw [hget] at hmem
        simp only [run_interpret_countingUniform_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩; exact ⟨rfl, hinv⟩
      | some bundle =>
        rw [hget] at hmem
        dsimp only at hmem
        rw [run_interpret_countingUniform_bind] at hmem
        simp only [run_interpret_countingUniform_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨bRes, c1⟩, hbmem, hres⟩
        rcases F.frostOracleBindFold_countingUniform_supp d pk _ _ _ width _ ro nextIdx hinv
            bRes c1 hbmem with ⟨hc1, _, hinv1⟩
        rcases hres with ⟨rfl, rfl⟩
        refine ⟨hc1, ?_⟩
        dsimp only
        split_ifs
        · exact F.roEntryInv_cons_msg hinv1
        · exact F.roEntryInv_cons_false _ _ _ hinv1
    · rw [run_interpret_countingUniform_pure] at hmem
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩; exact ⟨rfl, hinv⟩

private lemma frostForkOracleStep_countingUniform_signValid
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) (parties threshold width : ℕ)
    (pk : List Bool) (vks : List (List Bool)) (corrupt : List ℕ)
    (simBank : List FROSTSimBundle) (word : List Bool)
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (msgs : List (List Bool))
    (nextIdx simIdx : ℕ) (hinv : F.ROEntryInv d pk msgs ro nextIdx)
    (hv : (frostQuorumValid parties threshold (decFROSTSignReq.decode word).1 &&
      F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode word).1
        (decFROSTSignReq.decode word).2.2) = true)
    (hsim : ∀ b ∈ simBank, b.1.length = width) :
    ((OracleComp.interpret OracleComp.countingUniform
        ((F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank
          (false, word)).run (ro, msgs, nextIdx, simIdx))).run nextIdx).map
        (fun x => (x.1.1, stripTag x.1.2.1, x.1.2.2.1, x.1.2.2.2.2)) =
      F.frostSimPreHandler isElem d parties threshold width pk vks corrupt simBank
        (false, word) (stripTag ro, msgs, simIdx) := by
  rw [frostForkOracleStep_run_false]
  dsimp only [frostSimPreHandler, frostSimPreSignStep]
  simp only [hv, ↓reduceIte]
  cases hget : simBank[simIdx]? with
  | none =>
    simp [pmf_map_eq_bind]
  | some bundle =>
    have hbl : bundle.1.length = width := hsim bundle (List.mem_of_getElem? hget)
    set cSim : BitString width := fun i => bundle.1.getD i false
    have hcn : ofBits (List.ofFn cSim) = ofBits bundle.1 := by
      rw [list_ofFn_getD_eq bundle.1 hbl]
    set req := decFROSTSignReq.decode word
    set honestNonces := (req.1.filter fun i => !corrupt.contains i).zip bundle.2
    set commitsB := F.frostSimCommitsB d req.1 corrupt vks req.2.2 honestNonces (ofBits bundle.1)
    have hbf := F.frostOracleBindFold_countingUniform d pk req.2.1 msgs commitsB width req.1
      ro nextIdx hinv
    dsimp only [frostSimUnifTail]
    rw [hcn, PMF.map_comp, ← hbf, PMF.map_comp]
    rw [run_interpret_countingUniform_bind]
    simp only [run_interpret_countingUniform_pure, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]
    congr 1; funext ⟨bRes, c1⟩
    rw [lookup_stripTag]
    cases bRes.2.1.lookup (F.frostSigPayload d (F.frostGroupCommitWord isElem d
      ((commitsB.map Prod.snd).zip (bRes.1.map ofBits))) pk req.2.1) <;> simp [stripTag]

private lemma frostForkOracleStep_countingUniform (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) (simBank : List FROSTSimBundle) (q : Bool × List Bool)
    (st : FROSTForkOracleState width) (hinv : F.ROEntryInv d pk st.2.1 st.1 st.2.2.1)
    (hsim : ∀ b ∈ simBank, b.1.length = width) :
    ((OracleComp.interpret OracleComp.countingUniform
        ((F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank q).run
          st)).run st.2.2.1).map
        (fun x => (x.1.1, stripTag x.1.2.1, x.1.2.2.1, x.1.2.2.2.2)) =
      F.frostSimPreHandler isElem d parties threshold width pk vks corrupt simBank q
        (stripTag st.1, st.2.1, st.2.2.2) := by
  rcases q with ⟨op, word⟩
  rcases st with ⟨ro, msgs, nextIdx, simIdx⟩
  cases op with
  | true =>
    have hstep := F.frostOracleROStep_countingUniform d pk msgs width word ro nextIdx hinv
    rw [frostForkOracleStep_run_true, run_interpret_countingUniform_bind]
    dsimp only [frostSimPreHandler]
    simp only [run_interpret_countingUniform_pure, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
    rw [← hstep.1, pmf_map_eq_bind, PMF.bind_bind]
    simp [PMF.pure_bind]
  | false =>
    by_cases hv : (frostQuorumValid parties threshold (decFROSTSignReq.decode word).1 &&
        F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode word).1
          (decFROSTSignReq.decode word).2.2) = true
    · exact F.frostForkOracleStep_countingUniform_signValid isElem d parties threshold width pk vks
        corrupt simBank word ro msgs nextIdx simIdx hinv hv hsim
    · have hvf : (frostQuorumValid parties threshold (decFROSTSignReq.decode word).1 &&
          F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode word).1
            (decFROSTSignReq.decode word).2.2) = false := Bool.eq_false_iff.mpr hv
      rw [frostForkOracleStep_run_false]
      dsimp only [frostSimPreHandler, frostSimPreSignStep]
      simp [hvf, pmf_map_eq_bind]

private lemma run_interpret_liftBind_gen {m : Type → Type} [Monad m]
    {ι σ α : Type} {spec : ι → Type} (h : (q : ι) → StateT σ m (spec q)) (q : ι)
    (cont : spec q → OracleComp spec α) (s : σ) :
    (OracleComp.interpret h (PFunctor.FreeM.liftBind q cont)).run s =
      (h q s) >>= fun x => (OracleComp.interpret h (cont x.1)).run x.2 := rfl

private lemma run_interpret_pure_gen {m : Type → Type} [Monad m]
    {ι σ α : Type} {spec : ι → Type} (h : (q : ι) → StateT σ m (spec q)) (a : α) (s : σ) :
    (OracleComp.interpret h (PFunctor.FreeM.pure a)).run s = pure (a, s) := rfl

private lemma run_interpret_query_bind_gen {m : Type → Type} [Monad m] [LawfulMonad m]
    {ι σ α : Type} {spec : ι → Type} (h : (q : ι) → StateT σ m (spec q)) (q : ι)
    (cont : spec q → OracleComp spec α) (s : σ) :
    (OracleComp.interpret h (OracleComp.query q >>= cont)).run s =
      (h q s) >>= fun x => (OracleComp.interpret h (cont x.1)).run x.2 := by
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
  rfl

private lemma frostForkRun_oracle_countingUniform_supp (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) (simBank : List FROSTSimBundle) {α : Type}
    (p : OracleComp (fun _ : Bool × List Bool => List Bool) α) :
    ∀ (st : FROSTForkOracleState width),
      F.ROEntryInv d pk st.2.1 st.1 st.2.2.1 →
      ∀ out c', (out, c') ∈ ((OracleComp.interpret OracleComp.countingUniform
          ((OracleComp.interpret
            (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank)
            p).run st)).run st.2.2.1).support →
        out.2.2.2.1 = c' ∧ F.ROEntryInv d pk out.2.2.1 out.2.1 c' := by
  induction p with
  | pure a =>
    intro st hinv out c' hmem
    rw [run_interpret_pure_gen, run_interpret_countingUniform_pure] at hmem
    simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩; exact ⟨rfl, hinv⟩
  | liftBind q cont ih =>
    intro st hinv out c' hmem
    rw [run_interpret_liftBind_gen, run_interpret_countingUniform_bind] at hmem
    simp only [PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨r1, c1⟩, hrmem, hcmem⟩
    rcases F.frostForkOracleStep_countingUniform_supp isElem d parties threshold width pk vks
        corrupt simBank q st hinv hrmem with ⟨hc1, hinv1⟩
    subst hc1
    exact ih r1.1 r1.2 hinv1 out c' hcmem

private lemma frostForkRun_oracle_countingUniform_law (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) (simBank : List FROSTSimBundle) (hsim : ∀ b ∈ simBank, b.1.length = width)
    {α : Type} (p : OracleComp (fun _ : Bool × List Bool => List Bool) α) :
    ∀ (st : FROSTForkOracleState width),
      F.ROEntryInv d pk st.2.1 st.1 st.2.2.1 →
      ((OracleComp.interpret OracleComp.countingUniform
          ((OracleComp.interpret
            (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank)
            p).run st)).run st.2.2.1).map
          (fun x => (x.1.1, stripTag x.1.2.1, x.1.2.2.1, x.1.2.2.2.2)) =
        (OracleComp.interpret
          (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt simBank) p).run
          (stripTag st.1, st.2.1, st.2.2.2) := by
  induction p with
  | pure a =>
    intro st _
    rw [run_interpret_pure_gen, run_interpret_pure_gen, run_interpret_countingUniform_pure]
    simp [pmf_map_eq_bind]
  | liftBind q cont ih =>
    intro st hinv
    rw [run_interpret_liftBind_gen, run_interpret_countingUniform_bind, pmf_map_eq_bind,
      PMF.bind_bind, run_interpret_liftBind_gen]
    change _ = (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt simBank q
      (stripTag st.1, st.2.1, st.2.2.2)).bind fun x => _
    have hcongr :
        ((OracleComp.interpret OracleComp.countingUniform
            (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank q
              st)).run st.2.2.1).bind (fun r =>
          ((OracleComp.interpret OracleComp.countingUniform
              ((OracleComp.interpret
                (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank)
                (cont r.1.1)).run r.1.2)).run r.2).map
            (fun x => (x.1.1, stripTag x.1.2.1, x.1.2.2.1, x.1.2.2.2.2))) =
        ((OracleComp.interpret OracleComp.countingUniform
            (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank q
              st)).run st.2.2.1).bind (fun r =>
          (OracleComp.interpret
            (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt simBank)
            (cont r.1.1)).run (stripTag r.1.2.1, r.1.2.2.1, r.1.2.2.2.2)) := by
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r1, c1⟩ hrmem => ?_
      rcases F.frostForkOracleStep_countingUniform_supp isElem d parties threshold width pk vks
          corrupt simBank q st hinv hrmem with ⟨hc1, hinv1⟩
      subst hc1
      exact ih r1.1 r1.2 hinv1
    simp_rw [← pmf_map_eq_bind] at hcongr ⊢
    rw [hcongr]
    have hstepEq := F.frostForkOracleStep_countingUniform isElem d parties threshold width pk vks
      corrupt simBank q st hinv hsim
    have hrun :
        (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank q).run st =
        F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank q st := rfl
    rw [← hrun, ← hstepEq]
    simp [pmf_map_eq_bind, PMF.bind_bind]

private lemma le_of_mem_run_interpret_countingUniform {Q H α : Type} [Fintype H] [Nonempty H]
    {p : OracleComp (fun _ : Q => H) α} {B : ℕ} (hp : p.IsQueryBounded B) :
    ∀ {c : ℕ} {a : α} {c' : ℕ},
      (a, c') ∈ ((OracleComp.interpret OracleComp.countingUniform p).run c).support →
      c' ≤ c + B := by
  induction hp with
  | pure a n =>
    intro c x c' hmem
    simp only [run_interpret_countingUniform_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; omega
  | liftBind q cont n _ ih =>
    intro c x c' hmem
    rw [run_interpret_countingUniform_bind] at hmem
    simp only [run_interpret_countingUniform_query, pmf_map_eq_bind, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hmem
    rcases hmem with ⟨⟨_, _⟩, ⟨_, _, rfl, rfl⟩, hc⟩
    exact (ih _ hc).trans (by omega)

private lemma frostForkOracleFinal_countingUniform (d : F.Desc) (pk : List Bool) {width : ℕ}
    (out : List Bool × FROSTForkOracleState width) (cMid qCount : ℕ)
    (hlt : cMid < qCount) (hc : out.2.2.2.1 = cMid)
    (hinv : F.ROEntryInv d pk out.2.2.1 out.2.1 cMid) :
    ((OracleComp.interpret OracleComp.countingUniform
        (F.frostForkOracleFinal d pk out)).run cMid).map
        (fun run => (OracleComp.validIndex qCount run.2 run.1.1).isSome) =
      let resWord := (Decoder.bits.pair Decoder.bits).decode out.1
      if resWord.1 ∈ out.2.2.1 then PMF.pure false
      else (ProbOracleComp.runWith (frostLazyROM width)
        (F.frostVerifyWord d width pk resWord.1 resWord.2) (stripTag out.2.1)).map Prod.fst := by
  dsimp only [frostForkOracleFinal]
  by_cases hm : out.2.2.1.contains ((Decoder.bits.pair Decoder.bits).decode out.1).1 = true
  · have hm' : ((Decoder.bits.pair Decoder.bits).decode out.1).1 ∈ out.2.2.1 :=
      List.contains_iff_mem.mp hm
    simp only [hm, ↓reduceIte, hm', run_interpret_countingUniform_pure, pmf_map_eq_bind,
      PMF.pure_bind, OracleComp.validIndex, Option.bind_none, Option.isSome_none]
  · have hmf : out.2.2.1.contains ((Decoder.bits.pair Decoder.bits).decode out.1).1 = false :=
      Bool.eq_false_iff.mpr hm
    have hm' : ((Decoder.bits.pair Decoder.bits).decode out.1).1 ∉ out.2.2.1 :=
      fun h => hm (List.contains_iff_mem.mpr h)
    set resWord := (Decoder.bits.pair Decoder.bits).decode out.1
    set msg := resWord.1
    set tz := (Decoder.bits.pair Decoder.bits).decode resWord.2
    set sigPt := F.frostSigPayload d tz.1 pk msg
    have htake : ∀ c : BitString width, List.take width (List.ofFn c) = List.ofFn c :=
      fun c => List.take_of_length_le (by simp)
    simp only [hmf, Bool.false_eq_true, ↓reduceIte, hm', frostVerifyWord,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, pmf_map_eq_bind]
    dsimp only [frostLazyROM]
    rw [lookup_stripTag]
    cases hl : out.2.1.lookup sigPt with
    | some p =>
      have hp_mem := List.mem_of_lookup_eq_some hl
      have htrue : p.2.1 = true := by
        by_contra hf
        obtain ⟨R', m', hpt, hm''⟩ := (hinv (sigPt, p) hp_mem).2 (Bool.eq_false_iff.mpr hf)
        have hmEq := (F.frostSigPayload_injective hpt).2.2.2
        exact hm' (hmEq ▸ hm'')
      have hp_lt : p.2.2 < cMid := (hinv (sigPt, p) hp_mem).1 htrue
      simp only [htrue, Bool.true_and, Option.map_some]
      dsimp only [tz] at *
      cases hv : F.encodeSchnorrVerify d pk ((Decoder.bits.pair Decoder.bits).decode resWord.2).1
          (List.ofFn p.1) ((Decoder.bits.pair Decoder.bits).decode resWord.2).2 <;>
        simp [OracleComp.validIndex, Nat.lt_trans hp_lt hlt, hp_lt, htake p.1, hv]
    | none =>
      simp only [Option.map_none, run_interpret_countingUniform_bind,
        run_interpret_countingUniform_query, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
      congr 1; funext x
      rw [hc]
      dsimp only [tz] at *
      cases hv : F.encodeSchnorrVerify d pk ((Decoder.bits.pair Decoder.bits).decode resWord.2).1
          (List.ofFn x) ((Decoder.bits.pair Decoder.bits).decode resWord.2).2
      · simp [htake x, hv, OracleComp.validIndex]
      · simp [htake x, hv, OracleComp.validIndex, hlt]

private lemma run_interpret_frostForkOracleStep_isQueryBounded
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) (parties threshold width : ℕ)
    (pk : List Bool) (vks : List (List Bool)) (corrupt : List ℕ)
    (simBank : List FROSTSimBundle) {α : Type}
    {p : OracleComp (fun _ : Bool × List Bool => List Bool) α} {B : ℕ}
    (hp : OracleComp.IsCostBounded (fun _ => 1) p B) (st : FROSTForkOracleState width) :
    ((OracleComp.interpret
      (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank) p).run
      st).IsQueryBounded (B * (parties + 1)) :=
  OracleComp.IsCostBounded.run_interpret
    (F.isQueryBounded_frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank)
    (isCostBounded_scale (parties + 1) hp) st

private theorem countingUniform_frostForkOracleProg_eq
    (isElem : F.Desc × List Bool → Bool) {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg : ℕ)
    (static : FROSTForkStatic F) (n : ℕ) (forgeIn : List Bool) (budget : ℕ)
    (s : BitString budget × List FROSTSimBundle)
    (hsim : ∀ b ∈ s.2, b.1.length = static.2.2.2.1) :
    ((OracleComp.interpret OracleComp.countingUniform
        (F.frostForkOracleProg isElem machine c deg static n forgeIn budget s)).run 0).bind
      (fun run => PMF.pure
        (OracleComp.validIndex (budget * (static.2.1 + 1) + 1) run.2 run.1.1).isSome) =
    let (d, parties, threshold, width, pk, vks, corrupt) := static
    let inp := (encProd encUnary encBits) (n, forgeIn)
    let coins := (List.ofFn s.1).take (c * (inp.length + 1) ^ deg)
    ((OracleComp.interpret
        (F.frostSimPreHandler isElem d parties threshold width pk vks corrupt s.2)
        (machine.runCoins (fun op word => (OracleComp.query (op, word) :
          OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool))) coins inp)).run
        ([], [], 0)).bind fun (wOut, ro, signedMsgs, _) =>
      let resWord := (Decoder.bits.pair Decoder.bits).decode wOut
      if resWord.1 ∈ signedMsgs then PMF.pure false
      else (ProbOracleComp.runWith (frostLazyROM width)
        (F.frostVerifyWord d width pk resWord.1 resWord.2) ro).map Prod.fst := by
  rcases static with ⟨d, parties, threshold, width, pk, vks, corrupt⟩
  dsimp only at hsim
  dsimp only [frostForkOracleProg]
  set inp := (encProd encUnary encBits) (n, forgeIn)
  set coins := (List.ofFn s.1).take (c * (inp.length + 1) ^ deg)
  set prog := machine.runCoins (fun op word => (OracleComp.query (op, word) :
    OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool))) coins inp
  have hp : OracleComp.IsCostBounded (fun _ => 1) prog budget := by
    have h1 := Turing.MultiTapePTM.isCostBounded_runCoins machine
      (fun op word => (OracleComp.query (op, word) :
        OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)))
      1 (fun op word => OracleComp.IsCostBounded.query (cost := fun _ => 1) (op, word)) coins inp
    exact h1.mono (by dsimp only [coins]; rw [mul_one, List.length_take]; exact
      (Nat.min_le_right _ _).trans (by simp))
  have hqb := F.run_interpret_frostForkOracleStep_isQueryBounded isElem d parties threshold width pk
    vks corrupt s.2 hp ([], [], 0, 0)
  have hlaw := F.frostForkRun_oracle_countingUniform_law isElem d parties threshold width pk vks
    corrupt s.2 hsim prog ([], [], 0, 0) (fun _ h => by cases h)
  have hnil : stripTag ([] : List (List Bool × BitString width × (Bool × ℕ))) = [] := rfl
  rw [hnil] at hlaw
  rw [run_interpret_countingUniform_bind, PMF.bind_bind]
  have hcongr :
      ((OracleComp.interpret OracleComp.countingUniform ((OracleComp.interpret
          (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt s.2) prog).run
          ([], [], 0, 0))).run 0).bind (fun y =>
        ((OracleComp.interpret OracleComp.countingUniform
            (F.frostForkOracleFinal d pk y.1)).run y.2).bind fun run =>
          PMF.pure (OracleComp.validIndex (budget * (parties + 1) + 1) run.2 run.1.1).isSome) =
      ((OracleComp.interpret OracleComp.countingUniform ((OracleComp.interpret
          (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt s.2) prog).run
          ([], [], 0, 0))).run 0).bind fun y =>
        let resWord := (Decoder.bits.pair Decoder.bits).decode y.1.1
        if resWord.1 ∈ y.1.2.2.1 then PMF.pure false
        else (ProbOracleComp.runWith (frostLazyROM width)
          (F.frostVerifyWord d width pk resWord.1 resWord.2) (stripTag y.1.2.1)).map Prod.fst := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨out, cMid⟩ hmem => ?_
    have hcm := le_of_mem_run_interpret_countingUniform hqb hmem
    rcases F.frostForkRun_oracle_countingUniform_supp isElem d parties threshold width pk vks
        corrupt s.2 prog ([], [], 0, 0) (fun _ h => by cases h) out cMid hmem with ⟨hc, hinv⟩
    exact F.frostForkOracleFinal_countingUniform d pk out cMid (budget * (parties + 1) + 1)
      (by omega) hc hinv
  rw [hcongr, ← hlaw, pmf_map_eq_bind, PMF.bind_bind]
  simp [PMF.pure_bind]

private def ROEntryMatch (banks : FROSTForkBanks) {width : ℕ}
    (eO : List Bool × BitString width × (Bool × ℕ)) (eF : FROSTForkEntry) : Prop :=
  eO.1 = eF.1 ∧ eO.2.2 = eF.2 ∧ List.ofFn eO.2.1 = frostROLookupWord banks eF.2.1 eF.2.2

private def ROOracleRel (banks : FROSTForkBanks) {width : ℕ}
    (roO : List (List Bool × BitString width × (Bool × ℕ))) (roF : List FROSTForkEntry) : Prop :=
  List.Forall₂ (ROEntryMatch banks) roO roF

private lemma roOracleRel_lookup (banks : FROSTForkBanks) {width : ℕ}
    {roO : List (List Bool × BitString width × (Bool × ℕ))} {roF : List FROSTForkEntry}
    (hrel : ROOracleRel banks roO roF) (w : List Bool) :
    match roO.lookup w, roF.lookup w with
    | none, none => True
    | some p, some t => p.2 = t ∧ List.ofFn p.1 = frostROLookupWord banks t.1 t.2
    | _, _ => False := by
  induction hrel with
  | nil => trivial
  | @cons eO eF lO lF hd htl ih =>
    rcases eO with ⟨kO, vO⟩
    rcases eF with ⟨kF, vF⟩
    rcases hd with ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    subst h1
    simp only [List.lookup_cons]
    cases w == kO
    · exact ih
    · exact ⟨h2, h3⟩

private lemma getD_ofFn_ofFn {qCount width : ℕ} (h : Fin qCount → BitString width)
    {idx : ℕ} (hlt : idx < qCount) :
    (List.ofFn fun i : Fin qCount => List.ofFn (h i)).getD idx [] = List.ofFn (h ⟨idx, hlt⟩) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hlt]

private lemma drop_ofFn_headD {qCount width : ℕ} (default : BitString width)
    (h : Fin qCount → BitString width) {idx : ℕ} (hlt : idx < qCount) :
    ((List.ofFn h).drop idx).headD default = h ⟨idx, hlt⟩ := by
  have h0 : ((List.ofFn h).drop idx)[0]? = some (h ⟨idx, hlt⟩) := by
    simp [hlt]
  cases hd : (List.ofFn h).drop idx with
  | nil => simp [hd] at h0
  | cons a l =>
    simp only [hd, List.getElem?_cons_zero, Option.some.injEq] at h0
    simpa [List.headD] using h0

private def ROEntryAddrInv {qCount width : ℕ} (h : Fin qCount → BitString width)
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (hist : List (List Bool)) : Prop :=
  ∀ e ∈ ro, e.2.2.1 = true →
    ∃ lt : e.2.2.2 < qCount, e.2.2.2 < hist.length ∧ e.2.1 = h ⟨e.2.2.2, lt⟩ ∧
      hist[e.2.2.2]? = some e.1

private lemma roEntryAddrInv_mono {qCount width : ℕ} (h : Fin qCount → BitString width)
    {ro : List (List Bool × BitString width × (Bool × ℕ))} {hist extra : List (List Bool)}
    (hinv : ROEntryAddrInv h ro hist) : ROEntryAddrInv h ro (hist ++ extra) := by
  intro e he ht
  rcases hinv e he ht with ⟨lt, hlen, hval, hq⟩
  exact ⟨lt, Nat.lt_of_lt_of_le hlen (by simp), hval, by rw [List.getElem?_append_left hlen, hq]⟩

private lemma roEntryAddrInv_cons_true {qCount width : ℕ} (h : Fin qCount → BitString width)
    {ro : List (List Bool × BitString width × (Bool × ℕ))} {hist : List (List Bool)}
    (w : List Bool) (hlt : hist.length < qCount) (hinv : ROEntryAddrInv h ro hist) :
    ROEntryAddrInv h ((w, h ⟨hist.length, hlt⟩, (true, hist.length)) :: ro) (hist ++ [w]) := by
  intro e he ht
  rcases List.mem_cons.mp he with rfl | he'
  · refine ⟨hlt, by simp, rfl, ?_⟩
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  · exact roEntryAddrInv_mono h hinv e he' ht

private lemma roEntryAddrInv_cons_false {qCount width : ℕ} (h : Fin qCount → BitString width)
    {ro : List (List Bool × BitString width × (Bool × ℕ))} {hist : List (List Bool)}
    (w : List Bool) (c : BitString width) (idx : ℕ) (hinv : ROEntryAddrInv h ro hist) :
    ROEntryAddrInv h ((w, c, (false, idx)) :: ro) hist := by
  intro e he ht
  rcases List.mem_cons.mp he with rfl | he'
  · cases ht
  · exact hinv e he' ht

private lemma frostOracleROStep_runWithAnswers {qCount width : ℕ} (default : BitString width)
    (h : Fin qCount → BitString width) (w : List Bool)
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (hist : List (List Bool))
    (hlt : hist.length < qCount) (hinv : ROEntryAddrInv h ro hist) :
    let res := OracleComp.runWithAnswers default (frostOracleROStep width w ro hist.length)
      ((List.ofFn h).drop hist.length)
    res.1.2.2 = hist.length + res.2.length ∧
    ROEntryAddrInv h res.1.2.1 (hist ++ res.2) ∧
    ∀ simBank roF,
      ROOracleRel (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank) ro roF →
      let resF := frostROStep
        (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank) w roF hist.length
      res.1.1 = resF.1 ∧ res.1.2.2 = resF.2.2 ∧
      ROOracleRel (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
        res.1.2.1 resF.2.1 := by
  dsimp only [frostOracleROStep]
  cases hl : ro.lookup w with
  | some p =>
    simp only [OracleComp.runWithAnswers_pure, List.length_nil, Nat.add_zero, List.append_nil]
    refine ⟨trivial, hinv, fun simBank roF hrel => ?_⟩
    have hlu := roOracleRel_lookup _ hrel w
    rw [hl] at hlu
    cases hf : roF.lookup w with
    | none => rw [hf] at hlu; exact False.elim hlu
    | some t =>
      rw [hf] at hlu
      dsimp only [frostROStep]
      rw [hf]
      exact ⟨hlu.2, rfl, hrel⟩
  | none =>
    rw [OracleComp.runWithAnswers_query_bind, OracleComp.runWithAnswers_pure,
      drop_ofFn_headD default h hlt]
    refine ⟨rfl, ?_, fun simBank roF hrel => ?_⟩
    · simpa using roEntryAddrInv_cons_true h w hlt hinv
    · have hlu := roOracleRel_lookup _ hrel w
      rw [hl] at hlu
      cases hf : roF.lookup w with
      | some t => rw [hf] at hlu; exact False.elim hlu
      | none =>
        have hbk : (List.ofFn fun i : Fin qCount => List.ofFn (h i))[hist.length]? =
            some (List.ofFn (h ⟨hist.length, hlt⟩)) := by
          simp only [List.getElem?_ofFn, hlt, ↓reduceDIte]
        dsimp only [frostROStep]
        rw [hf, hbk]
        refine ⟨rfl, rfl, List.Forall₂.cons ⟨rfl, rfl, ?_⟩ hrel⟩
        simp [frostROLookupWord, hlt]

private lemma frostOracleBindFoldAux_runWithAnswers_addr {qCount width : ℕ}
    (default : BitString width) (h : Fin qCount → BitString width) (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (quorum : List ℕ) :
    ∀ (accL : List (List Bool)) (roO : List (List Bool × BitString width × (Bool × ℕ)))
      (nextIdx : ℕ) (hist : List (List Bool)),
      nextIdx = hist.length →
      hist.length + quorum.length ≤ qCount →
      ROEntryAddrInv h roO hist →
      let res := OracleComp.runWithAnswers default
        (F.frostOracleBindFoldAux d pk msg commitsB width (accL, roO, nextIdx) quorum)
        ((List.ofFn h).drop hist.length)
      res.1.2.2 = hist.length + res.2.length ∧
      res.2.length ≤ quorum.length ∧
      ROEntryAddrInv h res.1.2.1 (hist ++ res.2) := by
  induction quorum with
  | nil =>
    intro accL roO nextIdx hist hnext _ hinv
    simp only [frostOracleBindFoldAux, List.foldlM_nil, OracleComp.runWithAnswers_pure,
      List.length_nil, Nat.add_zero, List.append_nil]
    exact ⟨hnext, Nat.zero_le _, hinv⟩
  | cons i rest ih =>
    intro accL roO nextIdx hist hnext hle hinv
    subst hnext
    rw [F.frostOracleBindFoldAux_cons, OracleComp.runWithAnswers_bind]
    dsimp only
    have hlt : hist.length < qCount := by simp only [List.length_cons] at hle; omega
    have hs := frostOracleROStep_runWithAnswers default h
      (F.frostBindPayload d pk i msg commitsB) roO hist hlt hinv
    set r1 := OracleComp.runWithAnswers default
      (frostOracleROStep width (F.frostBindPayload d pk i msg commitsB) roO hist.length)
      ((List.ofFn h).drop hist.length)
    have hr1_len : r1.2.length ≤ 1 := by
      dsimp only [r1, frostOracleROStep]; cases roO.lookup _ <;> simp
    have hdrop : ((List.ofFn h).drop hist.length).drop r1.2.length =
        (List.ofFn h).drop (hist ++ r1.2).length := by
      rw [List.drop_drop, List.length_append, Nat.add_comm]
    have hih := ih (r1.1.1 :: accL) r1.1.2.1 r1.1.2.2 (hist ++ r1.2)
      (by simpa [List.length_append] using hs.1)
      (by simp only [List.length_cons, List.length_append] at hle ⊢; omega) hs.2.1
    rw [← hdrop] at hih
    refine ⟨?_, ?_, by simpa only [List.append_assoc] using hih.2.2⟩
    · have h1 := hih.1
      simp only [List.length_append] at h1 ⊢
      omega
    · simp only [List.length_cons, List.length_append]
      have h21 := hih.2.1
      omega

private lemma frostBindStep_step_match {qCount width : ℕ} (default : BitString width)
    (h : Fin qCount → BitString width) (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (i : ℕ)
    (accL : List (List Bool)) (roO : List (List Bool × BitString width × (Bool × ℕ)))
    (hist : List (List Bool)) (hlt : hist.length < qCount) (hinv : ROEntryAddrInv h roO hist)
    (simBank : List FROSTSimBundle) (roFBase roFNew : List FROSTForkEntry) {maxRhos : ℕ}
    (hltm : accL.length < maxRhos)
    (hrel : ROOracleRel (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
      roO (roFNew ++ roFBase)) :
    let banks : FROSTForkBanks := (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
    let r1 := OracleComp.runWithAnswers default
      (frostOracleROStep width (F.frostBindPayload d pk i msg commitsB) roO hist.length)
      ((List.ofFn h).drop hist.length)
    let stepF := F.frostBindStep (d, pk, msg, commitsB, banks, roFBase, maxRhos)
      (accL, roFNew, hist.length) i
    stepF.1 = r1.1.1 :: accL ∧ stepF.2.2 = r1.1.2.2 ∧
    ROOracleRel banks r1.1.2.1 (stepF.2.1 ++ roFBase) := by
  have hs := frostOracleROStep_runWithAnswers default h (F.frostBindPayload d pk i msg commitsB)
    roO hist hlt hinv
  rcases hs.2.2 simBank (roFNew ++ roFBase) hrel with ⟨hval, hcnt, hrel1⟩
  dsimp only [frostBindStep]
  simp only [hltm, ↓reduceIte]
  cases hlk : (roFNew ++ roFBase).lookup (F.frostBindPayload d pk i msg commitsB) with
  | some tag =>
    dsimp only [frostROStep] at hval hcnt hrel1
    rw [hlk] at hval hcnt hrel1
    exact ⟨congrArg (· :: accL) hval.symm, hcnt.symm, hrel1⟩
  | none =>
    have hbk : (List.ofFn fun i : Fin qCount => List.ofFn (h i))[hist.length]? =
        some (List.ofFn (h ⟨hist.length, hlt⟩)) := by
      simp only [List.getElem?_ofFn, hlt, ↓reduceDIte]
    dsimp only [frostROStep] at hval hcnt hrel1 ⊢
    rw [hlk] at hval hcnt hrel1
    rw [hbk] at hval hcnt hrel1 ⊢
    exact ⟨congrArg (· :: accL) hval.symm, hcnt.symm, hrel1⟩

private lemma frostOracleBindFoldAux_runWithAnswers_rel {qCount width : ℕ}
    (default : BitString width) (h : Fin qCount → BitString width) (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (quorum : List ℕ) :
    ∀ (accL : List (List Bool)) (roO : List (List Bool × BitString width × (Bool × ℕ)))
      (nextIdx : ℕ) (hist : List (List Bool)),
      nextIdx = hist.length →
      hist.length + quorum.length ≤ qCount →
      ROEntryAddrInv h roO hist →
      ∀ simBank roFBase roFNew maxRhos,
        accL.length + quorum.length ≤ maxRhos →
        ROOracleRel (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
          roO (roFNew ++ roFBase) →
        let banks : FROSTForkBanks := (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
        let res := OracleComp.runWithAnswers default
          (F.frostOracleBindFoldAux d pk msg commitsB width (accL, roO, nextIdx) quorum)
          ((List.ofFn h).drop hist.length)
        let resF := quorum.foldl
          (F.frostBindStep (d, pk, msg, commitsB, banks, roFBase, maxRhos))
          (accL, roFNew, nextIdx)
        res.1.1 = resF.1 ∧ res.1.2.2 = resF.2.2 ∧
        ROOracleRel banks res.1.2.1 (resF.2.1 ++ roFBase) := by
  induction quorum with
  | nil =>
    intro accL roO nextIdx hist _ _ _ _ _ _ _ _ hrel
    exact ⟨rfl, rfl, hrel⟩
  | cons i rest ih =>
    intro accL roO nextIdx hist hnext hle hinv simBank roFBase roFNew maxRhos hmax hrel
    subst hnext
    dsimp only
    rw [F.frostOracleBindFoldAux_cons, List.foldl_cons, OracleComp.runWithAnswers_bind]
    have hlt : hist.length < qCount := by simp only [List.length_cons] at hle; omega
    have hs := frostOracleROStep_runWithAnswers default h
      (F.frostBindPayload d pk i msg commitsB) roO hist hlt hinv
    have hltm : accL.length < maxRhos := by
      have hlen : 0 < (i :: rest).length := by simp
      omega
    have hsm := F.frostBindStep_step_match default h d pk msg commitsB i accL roO hist hlt hinv
      simBank roFBase roFNew hltm hrel
    set r1 := OracleComp.runWithAnswers default
      (frostOracleROStep width (F.frostBindPayload d pk i msg commitsB) roO hist.length)
      ((List.ofFn h).drop hist.length)
    set stepF := F.frostBindStep (d, pk, msg, commitsB,
      (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank), roFBase, maxRhos)
      (accL, roFNew, hist.length) i
    have hr1_len : r1.2.length ≤ 1 := by
      dsimp only [r1, frostOracleROStep]; cases roO.lookup _ <;> simp
    have hdrop : ((List.ofFn h).drop hist.length).drop r1.2.length =
        (List.ofFn h).drop (hist ++ r1.2).length := by
      rw [List.drop_drop, List.length_append, Nat.add_comm]
    have hih := ih (r1.1.1 :: accL) r1.1.2.1 r1.1.2.2 (hist ++ r1.2)
      (by simpa [List.length_append] using hs.1)
      (by simp only [List.length_cons, List.length_append] at hle ⊢; omega) hs.2.1
      simBank roFBase stepF.2.1 maxRhos (by simp only [List.length_cons] at hmax ⊢; omega) hsm.2.2
    rw [← hdrop] at hih
    dsimp only [r1, stepF] at hsm hih ⊢
    rw [show F.frostBindStep (d, pk, msg, commitsB,
        (List.ofFn fun i => List.ofFn (h i), simBank), roFBase, maxRhos)
        (accL, roFNew, hist.length) i =
      ((F.frostBindStep (d, pk, msg, commitsB,
          (List.ofFn fun i => List.ofFn (h i), simBank), roFBase, maxRhos)
          (accL, roFNew, hist.length) i).1,
        (F.frostBindStep (d, pk, msg, commitsB,
          (List.ofFn fun i => List.ofFn (h i), simBank), roFBase, maxRhos)
          (accL, roFNew, hist.length) i).2.1,
        (F.frostBindStep (d, pk, msg, commitsB,
          (List.ofFn fun i => List.ofFn (h i), simBank), roFBase, maxRhos)
          (accL, roFNew, hist.length) i).2.2) from rfl, hsm.1, hsm.2.1]
    exact hih

private lemma frostOracleBindFold_runWithAnswers {qCount width : ℕ} (default : BitString width)
    (h : Fin qCount → BitString width) (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (roO : List (List Bool × BitString width × (Bool × ℕ)))
    (hist : List (List Bool)) (quorum : List ℕ)
    (hle : hist.length + quorum.length ≤ qCount) (hinv : ROEntryAddrInv h roO hist) :
    let res := OracleComp.runWithAnswers default
      (F.frostOracleBindFold d pk msg commitsB width roO hist.length quorum)
      ((List.ofFn h).drop hist.length)
    res.1.2.2 = hist.length + res.2.length ∧
    res.2.length ≤ quorum.length ∧
    ROEntryAddrInv h res.1.2.1 (hist ++ res.2) ∧
    (∀ simBank roF,
      ROOracleRel (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank) roO roF →
      let banks : FROSTForkBanks := (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
      let resF := F.frostBindFold d pk msg commitsB banks roF hist.length quorum
      res.1.1 = resF.1 ∧ res.1.2.2 = resF.2.2 ∧
      ROOracleRel banks res.1.2.1 (resF.2.1 ++ roF)) := by
  have ha := F.frostOracleBindFoldAux_runWithAnswers_addr default h d pk msg commitsB quorum []
    roO hist.length hist rfl hle hinv
  simp only [frostOracleBindFold, OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure,
    List.append_nil]
  refine ⟨ha.1, ha.2.1, ha.2.2, fun simBank roF hrel => ?_⟩
  have hr := F.frostOracleBindFoldAux_runWithAnswers_rel default h d pk msg commitsB quorum []
    roO hist.length hist rfl hle hinv simBank roF [] quorum.length (by simp)
    (by simpa using hrel)
  exact ⟨congrArg List.reverse hr.1, hr.2.1, hr.2.2⟩

private lemma frostForkOracleStep_runWithAnswers_addr (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) (simBank : List FROSTSimBundle) (q : Bool × List Bool)
    {qCount : ℕ} (default : BitString width) (h : Fin qCount → BitString width)
    (stO : FROSTForkOracleState width) (hist : List (List Bool))
    (hnext : stO.2.2.1 = hist.length) (hle : hist.length + (parties + 1) ≤ qCount)
    (hinv : ROEntryAddrInv h stO.1 hist) :
    let res := OracleComp.runWithAnswers default
      ((F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank q).run stO)
      ((List.ofFn h).drop hist.length)
    res.1.2.2.2.1 = hist.length + res.2.length ∧
    res.2.length ≤ parties + 1 ∧
    ROEntryAddrInv h res.1.2.1 (hist ++ res.2) := by
  rcases q with ⟨op, word⟩
  rcases stO with ⟨ro, msgs, nextIdx, simIdx⟩
  dsimp only at hnext hinv
  subst hnext
  cases op with
  | true =>
    have hs := frostOracleROStep_runWithAnswers default h word ro hist (by omega) hinv
    have hrlen : (OracleComp.runWithAnswers default (frostOracleROStep width word ro hist.length)
        ((List.ofFn h).drop hist.length)).2.length ≤ 1 := by
      dsimp only [frostOracleROStep]; cases ro.lookup word <;> simp
    simp only [StateT.run, frostForkOracleStep, OracleComp.runWithAnswers_bind,
      OracleComp.runWithAnswers_pure, List.append_nil]
    exact ⟨hs.1, by omega, hs.2.1⟩
  | false =>
    dsimp only [StateT.run, frostForkOracleStep]
    by_cases hv : (frostQuorumValid parties threshold (decFROSTSignReq.decode word).1 &&
        F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode word).1
          (decFROSTSignReq.decode word).2.2) = true
    · simp only [hv, ↓reduceIte]
      have hql : (decFROSTSignReq.decode word).1.length ≤ parties :=
        ((frostQuorumValid_iff parties threshold _).mp (Bool.and_eq_true_iff.mp hv).1).2.2.2
      cases hget : simBank[simIdx]? with
      | none =>
        simp only [OracleComp.runWithAnswers_pure, List.length_nil,
          Nat.add_zero, List.append_nil]
        exact ⟨by simp, Nat.zero_le _, hinv⟩
      | some bundle =>
        set req := decFROSTSignReq.decode word
        set honestNonces := (req.1.filter fun i => !corrupt.contains i).zip bundle.2
        set commitsB := F.frostSimCommitsB d req.1 corrupt vks req.2.2 honestNonces
          (ofBits bundle.1)
        have hbf := F.frostOracleBindFold_runWithAnswers default h d pk req.2.1 commitsB ro hist
          req.1 (by omega) hinv
        simp only [OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure,
          List.append_nil]
        dsimp only [req, honestNonces, commitsB] at hql hbf ⊢
        refine ⟨hbf.1, by omega, ?_⟩
        split_ifs
        · exact hbf.2.2.1
        · exact roEntryAddrInv_cons_false h _ _ simIdx hbf.2.2.1
    · have hvf : (frostQuorumValid parties threshold (decFROSTSignReq.decode word).1 &&
          F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode word).1
            (decFROSTSignReq.decode word).2.2) = false := Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte, OracleComp.runWithAnswers_pure,
        List.append_nil]
      exact ⟨by simp, Nat.zero_le _, hinv⟩

private lemma frostForkOracleStep_runWithAnswers_signValid_rel
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) (parties threshold width : ℕ)
    (pk : List Bool) (vks : List (List Bool)) (corrupt : List ℕ)
    (simBank : List FROSTSimBundle) (hsim : ∀ b ∈ simBank, b.1.length = width)
    (word : List Bool) {qCount : ℕ} (default : BitString width)
    (h : Fin qCount → BitString width)
    (ro : List (List Bool × BitString width × (Bool × ℕ))) (msgs : List (List Bool))
    (hist : List (List Bool)) (simIdx : ℕ) (roF : List FROSTForkEntry)
    (hle : hist.length + (parties + 1) ≤ qCount) (hinv : ROEntryAddrInv h ro hist)
    (hv : (frostQuorumValid parties threshold (decFROSTSignReq.decode word).1 &&
      F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode word).1
        (decFROSTSignReq.decode word).2.2) = true)
    (hrel : ROOracleRel (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank) ro roF) :
    let banks : FROSTForkBanks := (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
    let res := OracleComp.runWithAnswers default
      ((F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank
        (false, word)).run (ro, msgs, hist.length, simIdx)) ((List.ofFn h).drop hist.length)
    let resF := F.frostForkStep isElem (d, parties, threshold, width, pk, vks, corrupt) banks
      (false, word) (roF, msgs, hist.length, simIdx)
    res.1.1 = resF.1 ∧ res.1.2.2.1 = resF.2.2.1 ∧ res.1.2.2.2 = resF.2.2.2 ∧
    ROOracleRel banks res.1.2.1 resF.2.1 := by
  have hql : (decFROSTSignReq.decode word).1.length ≤ parties :=
    ((frostQuorumValid_iff parties threshold _).mp (Bool.and_eq_true_iff.mp hv).1).2.2.2
  dsimp only [StateT.run, frostForkOracleStep, frostForkStep, frostForkSignCore]
  simp only [hv, ↓reduceIte]
  cases hget : simBank[simIdx]? with
  | none => simp [hrel]
  | some bundle =>
    set req := decFROSTSignReq.decode word
    set cNat := ofBits bundle.1
    set honestNonces := (req.1.filter fun i => !corrupt.contains i).zip bundle.2
    set commitsB := F.frostSimCommitsB d req.1 corrupt vks req.2.2 honestNonces cNat
    have hbf := F.frostOracleBindFold_runWithAnswers default h d pk req.2.1 commitsB ro hist req.1
      (by omega) hinv
    rcases hbf.2.2.2 simBank roF hrel with ⟨hb1, hb2, hbRel⟩
    have hbl : bundle.1.length = width := hsim bundle (List.mem_of_getElem? hget)
    have hcSim : List.ofFn (fun i : Fin width => bundle.1.getD i false) =
        frostROLookupWord (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
          false simIdx := by
      rw [list_ofFn_getD_eq bundle.1 hbl]
      simp [frostROLookupWord, List.getD_eq_getElem?_getD, hget]
    set bO := (OracleComp.runWithAnswers default (F.frostOracleBindFold d pk req.2.1 commitsB width
      ro hist.length req.1) ((List.ofFn h).drop hist.length)).1
    set bF := F.frostBindFold d pk req.2.1 commitsB
      (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank) roF hist.length req.1
    set sigPt := F.frostSigPayload d (F.frostGroupCommitWord isElem d
      ((commitsB.map Prod.snd).zip (bO.1.map ofBits))) pk req.2.1
    have hlk :
        (bO.2.1.lookup sigPt).isSome =
        ((bF.2.1 ++ roF).lookup (F.frostSigPayload d (F.frostGroupCommitWord isElem d
          ((commitsB.map Prod.snd).zip (bF.1.map ofBits))) pk req.2.1)).isSome := by
      rw [← hb1]
      have hlu := roOracleRel_lookup _ hbRel sigPt
      cases h1 : bO.2.1.lookup sigPt with
      | none =>
        rw [h1] at hlu
        cases h2 : (bF.2.1 ++ roF).lookup sigPt with
        | none => rfl
        | some _ => rw [h2] at hlu; exact False.elim hlu
      | some _ =>
        rw [h1] at hlu
        cases h2 : (bF.2.1 ++ roF).lookup sigPt with
        | none => rw [h2] at hlu; exact False.elim hlu
        | some _ => rfl
    simp only [OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure]
    refine ⟨congrArg (fun x => encSilentOption (encList encFROSTShareReply)
      (some (F.frostSimReplies d corrupt commitsB honestNonces (x.map ofBits)))) hb1,
      rfl, Prod.ext hb2 rfl, ?_⟩
    change ROOracleRel _ (if (bO.2.1.lookup sigPt).isSome then bO.2.1 else _)
      (if ((bF.2.1 ++ roF).lookup _).isSome then bF.2.1 ++ roF else _)
    rw [hlk]
    split_ifs
    · exact hbRel
    · refine List.Forall₂.cons ⟨?_, rfl, hcSim⟩ hbRel
      dsimp only [bO, bF] at hb1
      exact congrArg (fun x => F.frostSigPayload d (F.frostGroupCommitWord isElem d
        ((commitsB.map Prod.snd).zip (x.map ofBits))) pk req.2.1) hb1

private lemma frostForkOracleStep_runWithAnswers_rel (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) (simBank : List FROSTSimBundle) (hsim : ∀ b ∈ simBank, b.1.length = width)
    (q : Bool × List Bool) {qCount : ℕ} (default : BitString width)
    (h : Fin qCount → BitString width) (stO : FROSTForkOracleState width)
    (roF : List FROSTForkEntry) (hist : List (List Bool))
    (hnext : stO.2.2.1 = hist.length) (hle : hist.length + (parties + 1) ≤ qCount)
    (hinv : ROEntryAddrInv h stO.1 hist)
    (hrel : ROOracleRel (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank) stO.1 roF) :
    let banks : FROSTForkBanks := (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
    let res := OracleComp.runWithAnswers default
      ((F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank q).run stO)
      ((List.ofFn h).drop hist.length)
    let resF := F.frostForkStep isElem (d, parties, threshold, width, pk, vks, corrupt) banks q
      (roF, stO.2.1, stO.2.2.1, stO.2.2.2)
    res.1.1 = resF.1 ∧ res.1.2.2.1 = resF.2.2.1 ∧ res.1.2.2.2 = resF.2.2.2 ∧
    ROOracleRel banks res.1.2.1 resF.2.1 := by
  rcases q with ⟨op, word⟩
  rcases stO with ⟨ro, msgs, nextIdx, simIdx⟩
  dsimp only at hnext hinv
  subst hnext
  cases op with
  | true =>
    have hs := frostOracleROStep_runWithAnswers default h word ro hist (by omega) hinv
    rcases hs.2.2 simBank roF hrel with ⟨h1, h2, h3⟩
    simp only [StateT.run, frostForkOracleStep, frostForkStep, OracleComp.runWithAnswers_bind,
      OracleComp.runWithAnswers_pure]
    exact ⟨h1, rfl, Prod.ext h2 rfl, h3⟩
  | false =>
    by_cases hv : (frostQuorumValid parties threshold (decFROSTSignReq.decode word).1 &&
        F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode word).1
          (decFROSTSignReq.decode word).2.2) = true
    · exact F.frostForkOracleStep_runWithAnswers_signValid_rel isElem d parties threshold width pk
        vks corrupt simBank hsim word default h ro msgs hist simIdx roF hle hinv hv hrel
    · have hvf : (frostQuorumValid parties threshold (decFROSTSignReq.decode word).1 &&
          F.frostCorruptCommitsValid isElem d corrupt (decFROSTSignReq.decode word).1
            (decFROSTSignReq.decode word).2.2) = false := Bool.eq_false_iff.mpr hv
      simp [StateT.run, frostForkOracleStep, frostForkStep, frostForkSignCore, hvf, hrel]

private def detRun {St α : Type} (step : Bool × List Bool → St → List Bool × St) :
    OracleComp (fun _ : Bool × List Bool => List Bool) α → St → α × St
  | .pure a, st => (a, st)
  | .liftBind q cont, st =>
    let r := step q st
    detRun step (cont r.1) r.2

private lemma eval_run_interpret_pure_step {α St : Type}
    (step : Bool × List Bool → St → List Bool × St)
    (p : OracleComp (fun _ : Bool × List Bool => List Bool) α) (st : St) :
    ProbComp.eval ((OracleComp.interpret (m := StateT St ProbComp)
        (fun req state => pure (step req state)) p).run st) =
      PMF.pure (detRun step p st) := by
  induction p generalizing st with
  | pure a => rfl
  | liftBind q cont ih =>
    change ProbComp.eval (((pure (step q st) : ProbComp (List Bool × St))) >>= fun r =>
      (OracleComp.interpret (m := StateT St ProbComp)
        (fun req state => pure (step req state)) (cont r.1)).run r.2) = _
    rw [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    exact ih (step q st).1 (step q st).2

private lemma frostForkRun_oracle_runWithAnswers_addr (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) (simBank : List FROSTSimBundle) {α : Type}
    {p : OracleComp (fun _ : Bool × List Bool => List Bool) α} {B : ℕ}
    (hp : OracleComp.IsCostBounded (fun _ => 1) p B)
    {qCount : ℕ} (default : BitString width) (h : Fin qCount → BitString width) :
    ∀ (stO : FROSTForkOracleState width) (hist : List (List Bool)),
      stO.2.2.1 = hist.length →
      hist.length + B * (parties + 1) ≤ qCount →
      ROEntryAddrInv h stO.1 hist →
      let res := OracleComp.runWithAnswers default
        ((OracleComp.interpret
          (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank) p).run
          stO)
        ((List.ofFn h).drop hist.length)
      res.1.2.2.2.1 = hist.length + res.2.length ∧
      res.2.length ≤ B * (parties + 1) ∧
      ROEntryAddrInv h res.1.2.1 (hist ++ res.2) := by
  induction hp with
  | pure a n =>
    intro stO hist hnext _ hinv
    simp only [OracleComp.interpret_pure, StateT.run_pure, OracleComp.runWithAnswers_pure,
      List.length_nil, Nat.add_zero, List.append_nil]
    exact ⟨hnext, Nat.zero_le _, hinv⟩
  | liftBind q cont n _ ih =>
    intro stO hist hnext hle hinv
    rw [Nat.succ_mul] at hle
    rw [run_interpret_query_bind_gen, OracleComp.runWithAnswers_bind]
    have hs := F.frostForkOracleStep_runWithAnswers_addr isElem d parties threshold width pk vks
      corrupt simBank q default h stO hist hnext (by omega) hinv
    dsimp only [StateT.run] at hs
    set r1 := OracleComp.runWithAnswers default
      (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank q stO)
      ((List.ofFn h).drop hist.length)
    have hdrop : ((List.ofFn h).drop hist.length).drop r1.2.length =
        (List.ofFn h).drop (hist ++ r1.2).length := by
      rw [List.drop_drop, List.length_append, Nat.add_comm]
    have hih := ih r1.1.1 r1.1.2 (hist ++ r1.2) (by simp [hs.1])
      (by simp only [List.length_append]; omega) hs.2.2
    rw [← hdrop] at hih
    simp only [List.length_append, List.append_assoc, Nat.succ_mul] at hih ⊢
    exact ⟨by omega, by omega, hih.2.2⟩

private lemma frostForkRun_oracle_runWithAnswers_rel (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool) (vks : List (List Bool))
    (corrupt : List ℕ) (simBank : List FROSTSimBundle) (hsim : ∀ b ∈ simBank, b.1.length = width)
    {α : Type} {p : OracleComp (fun _ : Bool × List Bool => List Bool) α} {B : ℕ}
    (hp : OracleComp.IsCostBounded (fun _ => 1) p B)
    {qCount : ℕ} (default : BitString width) (h : Fin qCount → BitString width) :
    ∀ (stO : FROSTForkOracleState width) (roF : List FROSTForkEntry) (hist : List (List Bool)),
      stO.2.2.1 = hist.length →
      hist.length + B * (parties + 1) ≤ qCount →
      ROEntryAddrInv h stO.1 hist →
      let banks : FROSTForkBanks := (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
      ROOracleRel banks stO.1 roF →
      let res := OracleComp.runWithAnswers default
        ((OracleComp.interpret
          (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank) p).run
          stO)
        ((List.ofFn h).drop hist.length)
      let resF := detRun (F.frostForkStep isElem (d, parties, threshold, width, pk, vks, corrupt)
        banks) p (roF, stO.2.1, stO.2.2.1, stO.2.2.2)
      res.1.1 = resF.1 ∧ res.1.2.2.1 = resF.2.2.1 ∧ res.1.2.2.2 = resF.2.2.2 ∧
      ROOracleRel banks res.1.2.1 resF.2.1 := by
  induction hp with
  | pure a n =>
    intro stO roF hist _ _ _ _ hrel
    exact ⟨rfl, rfl, rfl, hrel⟩
  | liftBind q cont n _ ih =>
    intro stO roF hist hnext hle hinv _ hrel
    rw [Nat.succ_mul] at hle
    have hsAddr := F.frostForkOracleStep_runWithAnswers_addr isElem d parties threshold width pk vks
      corrupt simBank q default h stO hist hnext (by omega) hinv
    have hs := F.frostForkOracleStep_runWithAnswers_rel isElem d parties threshold width pk vks
      corrupt simBank hsim q default h stO roF hist hnext (by omega) hinv hrel
    dsimp only [StateT.run] at hsAddr hs
    rw [run_interpret_query_bind_gen, OracleComp.runWithAnswers_bind]
    set r1 := OracleComp.runWithAnswers default
      (F.frostForkOracleStep isElem d parties threshold width pk vks corrupt simBank q stO)
      ((List.ofFn h).drop hist.length)
    have hdrop : ((List.ofFn h).drop hist.length).drop r1.2.length =
        (List.ofFn h).drop (hist ++ r1.2).length := by
      rw [List.drop_drop, List.length_append, Nat.add_comm]
    have hih := ih r1.1.1 r1.1.2 _ (hist ++ r1.2) (by simp [hsAddr.1])
      (by simp only [List.length_append]; omega) hsAddr.2.2 hs.2.2.2
    rw [← hdrop] at hih
    change _ ∧ _ ∧ _ ∧ _
    have hdet :
        detRun (F.frostForkStep isElem (d, parties, threshold, width, pk, vks, corrupt)
          (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank))
          (OracleComp.query q >>= cont) (roF, stO.2.1, stO.2.2.1, stO.2.2.2) =
        detRun (F.frostForkStep isElem (d, parties, threshold, width, pk, vks, corrupt)
          (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank))
          (cont (F.frostForkStep isElem (d, parties, threshold, width, pk, vks, corrupt)
            (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank) q
            (roF, stO.2.1, stO.2.2.1, stO.2.2.2)).1)
          ((F.frostForkStep isElem (d, parties, threshold, width, pk, vks, corrupt)
              (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank) q
              (roF, stO.2.1, stO.2.2.1, stO.2.2.2)).2.1,
            (F.frostForkStep isElem (d, parties, threshold, width, pk, vks, corrupt)
              (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank) q
              (roF, stO.2.1, stO.2.2.1, stO.2.2.2)).2.2.1,
            (F.frostForkStep isElem (d, parties, threshold, width, pk, vks, corrupt)
              (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank) q
              (roF, stO.2.1, stO.2.2.1, stO.2.2.2)).2.2.2.1,
            (F.frostForkStep isElem (d, parties, threshold, width, pk, vks, corrupt)
              (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank) q
              (roF, stO.2.1, stO.2.2.1, stO.2.2.2)).2.2.2.2) := rfl
    rw [hdet, ← hs.1, ← hs.2.1, ← (congrArg Prod.fst hs.2.2.1), ← (congrArg Prod.snd hs.2.2.1)]
    exact hih

private lemma runWithAnswers_frostForkOracleFinal_addr (d : F.Desc) (pk : List Bool)
    {width qCount : ℕ} (default : BitString width) (h : Fin qCount → BitString width)
    (out : List Bool × FROSTForkOracleState width) (hist : List (List Bool))
    (hnext : out.2.2.2.1 = hist.length) (hlt : hist.length < qCount)
    (hinv : ROEntryAddrInv h out.2.1 hist) :
    let res := OracleComp.runWithAnswers default (F.frostForkOracleFinal d pk out)
      ((List.ofFn h).drop hist.length)
    ∀ j : Fin qCount,
      OracleComp.validIndex qCount (hist.length + res.2.length) res.1.1 = some j →
      res.1.2.1 = List.ofFn (h j) ∧
      F.encodeSchnorrVerify d pk ((Decoder.bits.pair Decoder.bits).decode
        ((Decoder.bits.pair Decoder.bits).decode out.1).2).1 res.1.2.1 res.1.2.2 = true ∧
      (hist ++ res.2)[j.val]? = some (F.frostSigPayload d ((Decoder.bits.pair Decoder.bits).decode
        ((Decoder.bits.pair Decoder.bits).decode out.1).2).1 pk
        ((Decoder.bits.pair Decoder.bits).decode out.1).1) := by
  dsimp only [frostForkOracleFinal]
  set msg := ((Decoder.bits.pair Decoder.bits).decode out.1).1
  set tz := (Decoder.bits.pair Decoder.bits).decode
    ((Decoder.bits.pair Decoder.bits).decode out.1).2
  set sigPt := F.frostSigPayload d tz.1 pk msg
  intro j hj
  by_cases hm : out.2.2.1.contains msg = true
  · have hm' : msg ∈ out.2.2.1 := List.contains_iff_mem.mp hm
    simp [hm', OracleComp.validIndex] at hj
  · have hmf : out.2.2.1.contains msg = false := Bool.eq_false_iff.mpr hm
    have hm' : msg ∉ out.2.2.1 := fun h => hm (List.contains_iff_mem.mpr h)
    simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hj ⊢
    cases hl : out.2.1.lookup sigPt with
    | some p =>
      rw [hl] at hj
      by_cases hv : p.2.1 && F.encodeSchnorrVerify d pk tz.1 (List.ofFn p.1) tz.2 = true
      · have htrue : p.2.1 = true := (Bool.and_eq_true_iff.mp hv).1
        have hvf : F.encodeSchnorrVerify d pk tz.1 (List.ofFn p.1) tz.2 = true :=
          (Bool.and_eq_true_iff.mp hv).2
        simp only [htrue, hvf, Bool.and_self, ↓reduceIte, OracleComp.runWithAnswers_pure,
          List.length_nil, Nat.add_zero, List.append_nil] at hj ⊢
        rcases OracleComp.validIndex_eq_some hj with ⟨hpj, _⟩
        have hpeq : p.2.2 = j.val := Option.some.inj hpj
        rcases hinv (sigPt, p) (List.mem_of_lookup_eq_some hl) htrue with ⟨w, _, hc, hq⟩
        have hfin : (⟨p.2.2, w⟩ : Fin qCount) = j := Fin.ext hpeq
        rw [hfin] at hc
        rw [← hpeq, hc, hq]
        exact ⟨rfl, trivial, rfl⟩
      · have hvf : (p.2.1 && F.encodeSchnorrVerify d pk tz.1 (List.ofFn p.1) tz.2) = false :=
          Bool.eq_false_iff.mpr hv
        simp [hvf, OracleComp.runWithAnswers_pure, OracleComp.validIndex] at hj ⊢
    | none =>
      rw [hl] at hj
      simp only [OracleComp.runWithAnswers_query_bind, drop_ofFn_headD default h hlt] at hj ⊢
      by_cases hv : F.encodeSchnorrVerify d pk tz.1 (List.ofFn (h ⟨hist.length, hlt⟩)) tz.2 = true
      · simp only [hv, ↓reduceIte, OracleComp.runWithAnswers_pure,
          List.length_singleton] at hj
        rcases OracleComp.validIndex_eq_some hj with ⟨hpj, _⟩
        have hpeq : hist.length = j.val := by simpa [hnext] using Option.some.inj hpj
        have hfin : (⟨hist.length, hlt⟩ : Fin qCount) = j := Fin.ext hpeq
        rw [← hfin]
        simp only [hv, ↓reduceIte, OracleComp.runWithAnswers_pure]
        refine ⟨trivial, trivial, ?_⟩
        rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      · simp [hv, OracleComp.runWithAnswers_pure, OracleComp.validIndex] at hj

private lemma runWithAnswers_frostForkOracleFinal_some (d : F.Desc) (pk : List Bool)
    {width qCount : ℕ} (default : BitString width) (h : Fin qCount → BitString width)
    (simBank : List FROSTSimBundle) (out : List Bool × FROSTForkOracleState width)
    (roF : List FROSTForkEntry) (hist : List (List Bool)) (hlt : hist.length < qCount)
    (hinv : ROEntryAddrInv h out.2.1 hist)
    (hrel : ROOracleRel (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank) out.2.1 roF)
    (hmf : out.2.2.1.contains ((Decoder.bits.pair Decoder.bits).decode out.1).1 = false)
    {p : BitString width × (Bool × ℕ)}
    (hl : out.2.1.lookup (F.frostSigPayload d
      ((Decoder.bits.pair Decoder.bits).decode ((Decoder.bits.pair Decoder.bits).decode out.1).2).1
      pk ((Decoder.bits.pair Decoder.bits).decode out.1).1) = some p) :
    let banks : FROSTForkBanks := (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
    let res := OracleComp.runWithAnswers default (F.frostForkOracleFinal d pk out)
      ((List.ofFn h).drop hist.length)
    let resF := F.frostForkFinal d pk banks (out.1, roF, out.2.2.1, out.2.2.2)
    (OracleComp.validIndex qCount (hist.length + res.2.length) res.1.1).map (fun j => j.val + 1) =
      (if resF.1 == 0 then none else some resF.1) ∧
    (∀ j, resF.1 = j + 1 → res.1.2 = (resF.2.1, resF.2.2)) := by
  dsimp only [frostForkOracleFinal, frostForkFinal]
  set resWord := (Decoder.bits.pair Decoder.bits).decode out.1
  set msg := resWord.1
  set tz := (Decoder.bits.pair Decoder.bits).decode resWord.2
  set sigPt := F.frostSigPayload d tz.1 pk msg
  set banks : FROSTForkBanks := (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
  have hlu := roOracleRel_lookup banks hrel sigPt
  simp only [hmf, Bool.false_eq_true, ↓reduceIte, hl] at hlu ⊢
  cases hf : roF.lookup sigPt with
  | none => rw [hf] at hlu; exact False.elim hlu
  | some t =>
    rw [hf] at hlu; dsimp only at hlu; simp only [Option.elim_some]
    cases htrue : p.2.1 with
    | false =>
      have htf : t.1 = false := by rw [← hlu.1, htrue]
      exact ⟨by simp [htf, OracleComp.runWithAnswers_pure, OracleComp.validIndex],
        fun j hj => by simp [htf] at hj⟩
    | true =>
      have htt : t.1 = true := by rw [← hlu.1, htrue]
      have hteq : t.2 = p.2.2 := congrArg Prod.snd hlu.1.symm
      have hptlt : p.2.2 < hist.length :=
        (hinv (sigPt, p) (List.mem_of_lookup_eq_some hl) htrue).2.1
      have hltb : t.2 < banks.1.length := by
        simp only [banks, List.length_ofFn]; rw [← hlu.1]; omega
      have hp1 : frostROLookupWord (List.ofFn fun i => List.ofFn (h i), simBank) true p.2.2 =
          List.ofFn p.1 := by
        have := hlu.2; dsimp only [banks] at this; rw [htt, hteq] at this; exact this.symm
      dsimp only [banks] at hltb
      simp only [htt, ↓reduceIte, Bool.true_and, hteq, hp1]
      cases hv : F.encodeSchnorrVerify d pk tz.1 (List.ofFn p.1) tz.2
      · exact ⟨by simp [OracleComp.runWithAnswers_pure, OracleComp.validIndex],
          fun j hj => by simp at hj⟩
      · exact ⟨by simp [OracleComp.runWithAnswers_pure, OracleComp.validIndex,
          Nat.lt_trans hptlt hlt, hptlt],
          fun _ _ => by simp [OracleComp.runWithAnswers_pure, Nat.lt_trans hptlt hlt]⟩

private lemma runWithAnswers_frostForkOracleFinal_rel (d : F.Desc) (pk : List Bool)
    {width qCount : ℕ} (default : BitString width) (h : Fin qCount → BitString width)
    (simBank : List FROSTSimBundle) (out : List Bool × FROSTForkOracleState width)
    (roF : List FROSTForkEntry) (hist : List (List Bool))
    (hnext : out.2.2.2.1 = hist.length) (hlt : hist.length < qCount)
    (hinv : ROEntryAddrInv h out.2.1 hist)
    (hrel : ROOracleRel (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank) out.2.1 roF) :
    let banks : FROSTForkBanks := (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
    let res := OracleComp.runWithAnswers default (F.frostForkOracleFinal d pk out)
      ((List.ofFn h).drop hist.length)
    let resF := F.frostForkFinal d pk banks (out.1, roF, out.2.2.1, out.2.2.2)
    (OracleComp.validIndex qCount (hist.length + res.2.length) res.1.1).map (fun j => j.val + 1) =
      (if resF.1 == 0 then none else some resF.1) ∧
    (∀ j, resF.1 = j + 1 → res.1.2 = (resF.2.1, resF.2.2)) := by
  by_cases hm : out.2.2.1.contains ((Decoder.bits.pair Decoder.bits).decode out.1).1 = true
  · have hm' : ((Decoder.bits.pair Decoder.bits).decode out.1).1 ∈ out.2.2.1 :=
      List.contains_iff_mem.mp hm
    refine ⟨?_, fun j hj => ?_⟩
    · simp [frostForkOracleFinal, frostForkFinal, hm', OracleComp.validIndex]
    · simp [frostForkFinal, hm'] at hj
  · have hmf : out.2.2.1.contains ((Decoder.bits.pair Decoder.bits).decode out.1).1 = false :=
      Bool.eq_false_iff.mpr hm
    cases hl : out.2.1.lookup (F.frostSigPayload d
        ((Decoder.bits.pair Decoder.bits).decode
          ((Decoder.bits.pair Decoder.bits).decode out.1).2).1
        pk ((Decoder.bits.pair Decoder.bits).decode out.1).1) with
    | some p =>
      exact F.runWithAnswers_frostForkOracleFinal_some d pk default h simBank out roF hist hlt
        hinv hrel hmf hl
    | none =>
      dsimp only [frostForkOracleFinal, frostForkFinal]
      set resWord := (Decoder.bits.pair Decoder.bits).decode out.1
      set msg := resWord.1
      set tz := (Decoder.bits.pair Decoder.bits).decode resWord.2
      set sigPt := F.frostSigPayload d tz.1 pk msg
      set banks : FROSTForkBanks := (List.ofFn fun i : Fin qCount => List.ofFn (h i), simBank)
      have hlu := roOracleRel_lookup banks hrel sigPt
      simp only [hmf, Bool.false_eq_true, ↓reduceIte, hl] at hlu ⊢
      cases hf : roF.lookup sigPt with
      | some t => rw [hf] at hlu; exact False.elim hlu
      | none =>
        have hltb : out.2.2.2.1 < banks.1.length := by simp [banks, hnext, hlt]
        have hbk : banks.1.getD out.2.2.2.1 [] = List.ofFn (h ⟨hist.length, hlt⟩) := by
          simpa [banks, hnext] using getD_ofFn_ofFn h hlt
        dsimp only [banks] at hltb hbk
        simp only [Option.elim_none, hltb, hbk, OracleComp.runWithAnswers_query_bind,
          drop_ofFn_headD default h hlt]
        cases hv : F.encodeSchnorrVerify d pk tz.1 (List.ofFn (h ⟨hist.length, hlt⟩)) tz.2
        · exact ⟨by simp [OracleComp.runWithAnswers_pure, OracleComp.validIndex],
            fun j hj => by simp at hj⟩
        · exact ⟨by simp [OracleComp.runWithAnswers_pure, OracleComp.validIndex, hnext, hlt],
            fun _ _ => by simp [OracleComp.runWithAnswers_pure]⟩

private lemma frostForkProg_inner_bounded {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg n budget : ℕ)
    (forgeIn : List Bool) (coinsVec : BitString budget) :
    let inp := (encProd encUnary encBits) (n, forgeIn)
    let coins := (List.ofFn coinsVec).take (c * (inp.length + 1) ^ deg)
    OracleComp.IsCostBounded (fun _ => 1)
      (machine.runCoins (fun op word => (OracleComp.query (op, word) :
        OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool))) coins inp) budget := by
  have h1 := Turing.MultiTapePTM.isCostBounded_runCoins machine
    (fun op word => (OracleComp.query (op, word) :
      OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)))
    1 (fun op word => OracleComp.IsCostBounded.query (cost := fun _ => 1) (op, word))
    ((List.ofFn coinsVec).take (c * (((encProd encUnary encBits) (n, forgeIn)).length + 1) ^ deg))
    ((encProd encUnary encBits) (n, forgeIn))
  exact h1.mono (by
    rw [mul_one, List.length_take]
    exact (Nat.min_le_right _ _).trans (by simp))

private theorem runWithAnswers_frostForkOracleProg_addr
    (isElem : F.Desc × List Bool → Bool) {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg : ℕ)
    (static : FROSTForkStatic F) (n : ℕ) (forgeIn : List Bool) (budget : ℕ)
    (s : BitString budget × List FROSTSimBundle)
    (default : BitString static.2.2.2.1)
    (h : Fin (budget * (static.2.1 + 1) + 1) → BitString static.2.2.2.1)
    {j : Fin (budget * (static.2.1 + 1) + 1)} :
    let prog := F.frostForkOracleProg isElem machine c deg static n forgeIn budget s
    let out := OracleComp.runWithAnswers default (prog) (List.ofFn h)
    OracleComp.validIndex (budget * (static.2.1 + 1) + 1) out.2.length out.1.1 = some j →
    out.1.2.1 = List.ofFn (h j) ∧
    ∃ R msg,
      out.2[j.val]? = some (F.frostSigPayload static.1 R static.2.2.2.2.1 msg) ∧
      F.encodeSchnorrVerify static.1 static.2.2.2.2.1 R out.1.2.1 out.1.2.2 = true := by
  dsimp only [frostForkOracleProg]
  have hp := frostForkProg_inner_bounded machine c deg n budget forgeIn s.1
  have hr1 := F.frostForkRun_oracle_runWithAnswers_addr isElem static.1 static.2.1 static.2.2.1
    static.2.2.2.1 static.2.2.2.2.1 static.2.2.2.2.2.1 static.2.2.2.2.2.2 s.2 hp default h
    ([], [], 0, 0) [] rfl (by simp) (fun _ ha => by cases ha)
  dsimp only at hr1
  rw [List.length_nil, List.drop_zero, List.nil_append, Nat.zero_add] at hr1
  rw [OracleComp.runWithAnswers_bind]
  dsimp only
  set r1 := OracleComp.runWithAnswers default
    ((OracleComp.interpret
      (F.frostForkOracleStep isElem static.1 static.2.1 static.2.2.1 static.2.2.2.1
        static.2.2.2.2.1 static.2.2.2.2.2.1 static.2.2.2.2.2.2 s.2) _).run
      ([], [], 0, 0)) (List.ofFn h)
  have hr2 := F.runWithAnswers_frostForkOracleFinal_addr static.1 static.2.2.2.2.1 default h
    r1.1 r1.2 hr1.1 (by have := hr1.2.1; omega) hr1.2.2
  intro hj
  rw [List.length_append] at hj
  have hfin := hr2 j hj
  set msg := ((Decoder.bits.pair Decoder.bits).decode r1.1.1).1
  set tz := (Decoder.bits.pair Decoder.bits).decode
    ((Decoder.bits.pair Decoder.bits).decode r1.1.1).2
  exact ⟨hfin.1, tz.1, msg, hfin.2.2, hfin.2.1⟩

private theorem runWithAnswers_frostForkOracleProg_eq
    (isElem : F.Desc × List Bool → Bool) {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg : ℕ)
    (static : FROSTForkStatic F) (n : ℕ) (forgeIn : List Bool) (budget : ℕ)
    (s : BitString budget × List FROSTSimBundle)
    (hsim : ∀ b ∈ s.2, b.1.length = static.2.2.2.1)
    (default : BitString static.2.2.2.1)
    (h : Fin (budget * (static.2.1 + 1) + 1) → BitString static.2.2.2.1) :
    let qCount := budget * (static.2.1 + 1) + 1
    let banks : FROSTForkBanks := (List.ofFn fun i : Fin qCount => List.ofFn (h i), s.2)
    let out := OracleComp.runWithAnswers default
      (F.frostForkOracleProg isElem machine c deg static n forgeIn budget s) (List.ofFn h)
    let passPMF := ProbComp.eval (F.frostForkPass isElem machine c deg static
      (n, forgeIn, List.ofFn s.1) banks)
    ∃ resF, passPMF = PMF.pure resF ∧
      (OracleComp.validIndex qCount out.2.length out.1.1).map (fun j => j.val + 1) =
        (if resF.1 == 0 then none else some resF.1) ∧
      (∀ j, resF.1 = j + 1 → out.1.2 = (resF.2.1, resF.2.2)) := by
  dsimp only [frostForkOracleProg, frostForkPass, frostForkRun]
  let qCount := budget * (static.2.1 + 1) + 1
  let banks : FROSTForkBanks := (List.ofFn fun i : Fin qCount => List.ofFn (h i), s.2)
  let inp := (encProd encUnary encBits) (n, forgeIn)
  let coins := (List.ofFn s.1).take (c * (inp.length + 1) ^ deg)
  let inner := machine.runCoins (fun op word => (OracleComp.query (op, word) :
    OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool))) coins inp
  have hp := frostForkProg_inner_bounded machine c deg n budget forgeIn s.1
  have hr1a := F.frostForkRun_oracle_runWithAnswers_addr isElem static.1 static.2.1 static.2.2.1
    static.2.2.2.1 static.2.2.2.2.1 static.2.2.2.2.2.1 static.2.2.2.2.2.2 s.2 hp default h
    ([], [], 0, 0) [] rfl (by simp) (fun _ ha => by cases ha)
  have hr1r := F.frostForkRun_oracle_runWithAnswers_rel isElem static.1 static.2.1 static.2.2.1
    static.2.2.2.1 static.2.2.2.2.1 static.2.2.2.2.2.1 static.2.2.2.2.2.2 s.2 hsim hp default h
    ([], [], 0, 0) [] [] rfl (by simp) (fun _ ha => by cases ha) List.Forall₂.nil
  dsimp only at hr1a hr1r
  rw [List.length_nil, List.drop_zero, List.nil_append, Nat.zero_add] at hr1a
  rw [List.length_nil, List.drop_zero] at hr1r
  have hlift : machine.runCoins (fun op word => (ProbOracleComp.query (op, word) :
      WordOracleComp Bool (List Bool))) coins inp =
      OracleComp.interpret (fun q => (ProbOracleComp.query q : WordOracleComp Bool (List Bool)))
        inner := by
    rw [Turing.MultiTapePTM.interpret_runCoins machine]; rfl
  have heval : ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
      (fun m => StateT.lift (ProbComp.unifFin m))
      (fun req state => pure (F.frostForkStep isElem static banks req state)))
      (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins inp)).run
      ([], [], 0, 0)) =
      PMF.pure (detRun (F.frostForkStep isElem static banks) inner ([], [], 0, 0)) := by
    rw [hlift, interpret_sumHandler_lift_word, eval_run_interpret_pure_step]
  refine ⟨F.frostForkFinal static.1 static.2.2.2.2.1 banks
    (detRun (F.frostForkStep isElem static banks) inner ([], [], 0, 0)), ?_, ?_⟩
  · dsimp only [coins, inp, banks] at heval ⊢
    rw [ProbComp.eval_map, pmf_map_eq_bind]
    exact (congrArg (fun p : PMF (List Bool × FROSTForkState) => p.bind fun a =>
      PMF.pure (F.frostForkFinal static.1 static.2.2.2.2.1 banks a)) heval).trans
      (PMF.pure_bind _ _)
  · rw [OracleComp.runWithAnswers_bind]; dsimp only
    set r1 := OracleComp.runWithAnswers default
      ((OracleComp.interpret
        (F.frostForkOracleStep isElem static.1 static.2.1 static.2.2.1 static.2.2.2.1
          static.2.2.2.2.1 static.2.2.2.2.2.1 static.2.2.2.2.2.2 s.2) inner).run
        ([], [], 0, 0)) (List.ofFn h)
    have hr2 := F.runWithAnswers_frostForkOracleFinal_rel static.1 static.2.2.2.2.1 default h
      s.2 r1.1 _ r1.2 hr1a.1 (by have := hr1a.2.1; omega) hr1a.2.2 hr1r.2.2.2
    rcases hr1r with ⟨ha1, hm1, hns1, _⟩
    set resF := detRun (F.frostForkStep isElem static banks) inner ([], [], 0, 0)
    have hst : (r1.1.1, r1.1.2.2.1, r1.1.2.2.2) = (resF.1, resF.2.2.1, resF.2.2.2) :=
      Prod.ext ha1 (Prod.ext hm1 hns1)
    rcases resF with ⟨wOut, roOut, msgsOut, nextOut, simOut⟩
    dsimp only at hst hr2 ⊢
    obtain ⟨hw, hm⟩ := Prod.mk.inj hst
    obtain ⟨hm', hn'⟩ := Prod.mk.inj hm
    simpa only [List.length_append, hw, hm', hn'] using hr2

/-! #### Section 5.4: Forking, extraction, and EUF-CMA reduction -/

private lemma ofFn_bitString_injective {width : ℕ} :
    Function.Injective (fun b : BitString width => List.ofFn b) := by
  intro b₁ b₂ h
  funext i
  have hi := congrArg (fun l : List Bool => l[i]?) h
  simpa using hi

private lemma card_bitString_zmod_eq_le {width q : ℕ} (c : ZMod q) :
    (Finset.univ.filter fun b : BitString width =>
      (ofBits (List.ofFn b) : ZMod q) = c).card ≤ 2 ^ width / q + 1 := by
  have hinj : Function.Injective
      (fun b : {b : BitString width // (ofBits (List.ofFn b) : ZMod q) = c} =>
        (⟨ofBits (List.ofFn b.val) / q, Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt (by
          change (List.ofFn b.val).foldr Nat.bit 0 < 2 ^ width
          simpa [List.length_ofFn] using Nat.foldr_bit_lt (List.ofFn b.val))))⟩ :
          Fin (2 ^ width / q + 1))) := by
    rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ h
    have hdiv : ofBits (List.ofFn b₁) / q = ofBits (List.ofFn b₂) / q := by
      simpa using congrArg Fin.val h
    have hmodEq : ofBits (List.ofFn b₁) ≡ ofBits (List.ofFn b₂) [MOD q] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (hb₁.trans hb₂.symm)
    have hval : ofBits (List.ofFn b₁) = ofBits (List.ofFn b₂) := by
      calc ofBits (List.ofFn b₁)
          = q * (ofBits (List.ofFn b₁) / q) + ofBits (List.ofFn b₁) % q :=
            (Nat.div_add_mod _ q).symm
        _ = q * (ofBits (List.ofFn b₂) / q) + ofBits (List.ofFn b₂) % q := by
            rw [hdiv, hmodEq]
        _ = ofBits (List.ofFn b₂) := Nat.div_add_mod _ q
    have hlist : List.ofFn b₁ = List.ofFn b₂ :=
      ofBits_injective_of_length_eq (by simp) hval
    exact Subtype.ext (ofFn_bitString_injective hlist)
  simpa [Fintype.card_subtype] using
    (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_fin _)

private lemma mem_card_filter_zmod_le {width q : ℕ} (hq : 0 < q) (c : ZMod q) :
    ((Finset.univ.filter fun b : BitString width =>
        (ofBits (List.ofFn b) : ZMod q) = c).card : ℝ≥0) /
      (Fintype.card (BitString width) : ℝ≥0) ≤
        (1 : ℝ≥0) / q + (1 : ℝ≥0) / 2 ^ width := by
  have hcard : Fintype.card (BitString width) = 2 ^ width := by
    simp [BitString]
  have hpow : (0 : ℝ≥0) < (2 : ℝ≥0) ^ width := pow_pos (by norm_num) width
  have hq0 : (0 : ℝ≥0) < q := Nat.cast_pos.mpr hq
  have hdiv : ((2 ^ width / q : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ width / q := by
    rw [le_div_iff₀ hq0]
    exact_mod_cast Nat.div_mul_le_self (2 ^ width) q
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  calc ((Finset.univ.filter fun b : BitString width =>
        (ofBits (List.ofFn b) : ZMod q) = c).card : ℝ≥0) / (2 : ℝ≥0) ^ width
      ≤ (((2 ^ width / q : ℕ) : ℝ≥0) + 1) / (2 : ℝ≥0) ^ width := by
        gcongr
        exact_mod_cast card_bitString_zmod_eq_le c
    _ = ((2 ^ width / q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ width + 1 / (2 : ℝ≥0) ^ width := by
        rw [add_div]
    _ ≤ ((2 : ℝ≥0) ^ width / q) / (2 : ℝ≥0) ^ width + 1 / (2 : ℝ≥0) ^ width := by
        gcongr
    _ = (1 : ℝ≥0) / q + (1 : ℝ≥0) / 2 ^ width := by
        rw [div_div, mul_comm (q : ℝ≥0), ← div_div, div_self hpow.ne']

private lemma extractNat_cast_eq_of_encodeSchnorrVerify
    (d : F.Desc) (x : ZMod (F.order d))
    {R₁ R₂ c₁ z₁ c₂ z₂ msg₁ msg₂ : List Bool}
    (hpayload : F.frostSigPayload d R₁ (F.encode d (x • F.generator d)) msg₁ =
      F.frostSigPayload d R₂ (F.encode d (x • F.generator d)) msg₂)
    (hv₁ : F.encodeSchnorrVerify d (F.encode d (x • F.generator d)) R₁ c₁ z₁ = true)
    (hv₂ : F.encodeSchnorrVerify d (F.encode d (x • F.generator d)) R₂ c₂ z₂ = true)
    (hc : (ofBits c₁ : ZMod (F.order d)) ≠ (ofBits c₂ : ZMod (F.order d))) :
    (extractNat (F.order d) (ofBits c₁) (ofBits z₁) (ofBits c₂) (ofBits z₂) :
      ZMod (F.order d)) = x := by
  have hR : R₁ = R₂ := (F.frostSigPayload_injective hpayload).2.1
  subst hR
  have h1 := (F.encodeSchnorrVerify_eq_true_iff d (x • F.generator d) R₁ c₁ z₁).mp hv₁
  have h2 := (F.encodeSchnorrVerify_eq_true_iff d (x • F.generator d) R₁ c₂ z₂).mp hv₂
  have hgrp := F.encode_injective d (h1.symm.trans h2)
  have hlin : ((ofBits z₁ : ZMod (F.order d)) - (ofBits c₁ : ZMod (F.order d)) * x) •
      F.generator d =
    ((ofBits z₂ : ZMod (F.order d)) - (ofBits c₂ : ZMod (F.order d)) * x) •
      F.generator d := by
    simpa [sub_smul, mul_smul] using hgrp
  have hscalar := F.smul_generator_injective d hlin
  have hmul : ((ofBits c₁ : ZMod (F.order d)) - (ofBits c₂ : ZMod (F.order d))) * x =
      (ofBits z₁ : ZMod (F.order d)) - (ofBits z₂ : ZMod (F.order d)) := by
    linear_combination -hscalar
  have hx : x = ((ofBits c₁ : ZMod (F.order d)) - (ofBits c₂ : ZMod (F.order d)))⁻¹ *
      ((ofBits z₁ : ZMod (F.order d)) - (ofBits z₂ : ZMod (F.order d))) := by
    calc x = ((ofBits c₁ : ZMod (F.order d)) - (ofBits c₂ : ZMod (F.order d)))⁻¹ *
          (((ofBits c₁ : ZMod (F.order d)) - (ofBits c₂ : ZMod (F.order d))) * x) := by
            rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hc), one_mul]
      _ = _ := by rw [hmul]
  rw [extractNat_cast (q := F.order d) hc, hx]

private lemma runWithAnswers_queries_getElem?_eq_of_take {Query H α : Type} (default : H)
    (program : OracleComp (fun _ : Query => H) α) :
    ∀ (k : ℕ) (l₁ l₂ : List H),
      (∀ i < k, l₁.getD i default = l₂.getD i default) →
      (OracleComp.runWithAnswers default program l₁).2[k]? =
        (OracleComp.runWithAnswers default program l₂).2[k]? := by
  induction program using PFunctor.FreeM.induction with
  | pure a =>
    intro k l₁ l₂ _
    simp [OracleComp.runWithAnswers_pure]
  | lift_bind q cont ih =>
    intro k l₁ l₂ hagree
    change (OracleComp.runWithAnswers default (OracleComp.query q >>= cont) l₁).2[k]? =
      (OracleComp.runWithAnswers default (OracleComp.query q >>= cont) l₂).2[k]?
    rw [OracleComp.runWithAnswers_query_bind, OracleComp.runWithAnswers_query_bind]
    cases k with
    | zero => rfl
    | succ k' =>
      have h0 : l₁.headD default = l₂.headD default := by
        have h := hagree 0 (Nat.zero_lt_succ k')
        rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          ← List.head?_eq_getElem?, ← List.head?_eq_getElem?,
          ← List.headD_eq_head?, ← List.headD_eq_head?] at h
      have htail : ∀ i < k', l₁.tail.getD i default = l₂.tail.getD i default := by
        intro i hi
        have h := hagree (i + 1) (Nat.succ_lt_succ hi)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_tail] using h
      rw [← h0]
      exact ih (l₁.headD default) k' l₁.tail l₂.tail htail

private lemma fork_collision_pred_eq {S : Type} {width qCount : ℕ} (first : PMF S)
    (program : S → OracleComp (fun _ : List Bool => BitString width)
      (Option ℕ × List Bool × List Bool))
    (default : BitString width) (d : F.Desc)
    (haddr : ∀ (s : S) (h : Fin qCount → BitString width) (j : Fin qCount),
      (OracleComp.forkingAlgorithm default qCount program s h).1 = some j →
      (OracleComp.forkingAlgorithm default qCount program s h).2.1.2.1 = List.ofFn (h j)) :
    let reply : (Option ℕ × List Bool × List Bool) × List (List Bool) → BitString width :=
      fun r i => r.1.2.1[i.val]?.getD false
    (PMF.map
      (Option.any fun x =>
        decide ((ofBits x.2.1.1.2.1 : ZMod (F.order d)) =
          (ofBits x.2.2.1.2.1 : ZMod (F.order d))))
      (Forking.fork first (OracleComp.forkingAlgorithm default qCount program))) true =
    (PMF.map
      (Option.any fun x =>
        decide ((ofBits (List.ofFn (reply x.2.1)) : ZMod (F.order d)) =
          (ofBits (List.ofFn (reply x.2.2)) : ZMod (F.order d))))
      (Forking.fork first (OracleComp.forkingAlgorithm default qCount program))) true := by
  intro reply
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun r => ?_
  by_cases hmem :
      r ∈ (Forking.fork first (OracleComp.forkingAlgorithm default qCount program)).support
  · cases r with
    | none => simp
    | some x =>
      rcases x with ⟨j, a, b⟩
      obtain ⟨s, _, h, h', _, _, ha, hb⟩ := Forking.mem_support_fork hmem
      have ha_c : a.1.2.1 = List.ofFn (h j) := by
        have h1 : (OracleComp.forkingAlgorithm default qCount program s h).1 = some j := by
          rw [ha]
        have h2 := haddr s h j h1
        rwa [ha] at h2
      have hb_c : b.1.2.1 = List.ofFn (h' j) := by
        have h1 : (OracleComp.forkingAlgorithm default qCount program s h').1 = some j := by
          rw [hb]
        have h2 := haddr s h' j h1
        rwa [hb] at h2
      have hra : reply a = h j := by
        funext i; simp [reply, ha_c]
      have hrb : reply b = h' j := by
        funext i; simp [reply, hb_c]
      simp [ha_c, hb_c, hra, hrb]
  · have hz : (Forking.fork first (OracleComp.forkingAlgorithm default qCount program)) r = 0 := by
      simpa [PMF.mem_support_iff] using hmem
    simp [hz]

private lemma prob_fork_collision_mod_le {S : Type} {width qCount : ℕ} (first : PMF S)
    (program : S → OracleComp (fun _ : List Bool => BitString width)
      (Option ℕ × List Bool × List Bool))
    (default : BitString width) (d : F.Desc)
    (haddr : ∀ (s : S) (h : Fin qCount → BitString width) (j : Fin qCount),
      (OracleComp.forkingAlgorithm default qCount program s h).1 = some j →
      (OracleComp.forkingAlgorithm default qCount program s h).2.1.2.1 = List.ofFn (h j)) :
    (PMF.map
      (Option.any fun x =>
        decide ((ofBits x.2.1.1.2.1 : ZMod (F.order d)) =
          (ofBits x.2.2.1.2.1 : ZMod (F.order d))))
      (Forking.fork first (OracleComp.forkingAlgorithm default qCount program))) true ≤
      (((1 : ℝ≥0) / F.order d + (1 : ℝ≥0) / 2 ^ width : ℝ≥0) : ENNReal) := by
  let reply : (Option ℕ × List Bool × List Bool) × List (List Bool) → BitString width :=
    fun r i => r.1.2.1[i.val]?.getD false
  have hreply : ∀ s (h : Fin qCount → BitString width) (j : Fin qCount),
      (OracleComp.forkingAlgorithm default qCount program s h).1 = some j →
      reply (OracleComp.forkingAlgorithm default qCount program s h).2 = h j := by
    intro s h j hj
    funext i
    simp [reply, haddr s h j hj]
  let bad : BitString width → BitString width → Bool := fun b₁ b₂ =>
    decide ((ofBits (List.ofFn b₁) : ZMod (F.order d)) =
      (ofBits (List.ofFn b₂) : ZMod (F.order d)))
  rw [F.fork_collision_pred_eq first program default d haddr]
  refine (Forking.bad_reply_le first (OracleComp.forkingAlgorithm default qCount program)
    reply hreply bad).trans ?_
  refine Finset.sup_le fun c _ => ?_
  have hpmf : (PMF.map (bad c) (PMF.uniformOfFintype (BitString width))) true =
      ((Finset.univ.filter fun b : BitString width =>
        (ofBits (List.ofFn b) : ZMod (F.order d)) =
          (ofBits (List.ofFn c) : ZMod (F.order d))).card : ENNReal) /
        (Fintype.card (BitString width) : ENNReal) := by
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, bad]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      ENNReal.div_eq_inv_mul, mul_comm]
    have hfilt : (Finset.univ.filter fun x : BitString width =>
        true = decide ((ofBits (List.ofFn c) : ZMod (F.order d)) =
          (ofBits (List.ofFn x) : ZMod (F.order d)))) =
        Finset.univ.filter (fun b : BitString width =>
          (ofBits (List.ofFn b) : ZMod (F.order d)) =
            (ofBits (List.ofFn c) : ZMod (F.order d))) := by
      ext b
      simp [eq_comm]
    rw [hfilt]
  rw [hpmf]
  have hcast : ((Finset.univ.filter fun b : BitString width =>
        (ofBits (List.ofFn b) : ZMod (F.order d)) =
          (ofBits (List.ofFn c) : ZMod (F.order d))).card : ℝ≥0∞) /
      (Fintype.card (BitString width) : ℝ≥0∞) =
      ((((Finset.univ.filter fun b : BitString width =>
        (ofBits (List.ofFn b) : ZMod (F.order d)) =
          (ofBits (List.ofFn c) : ZMod (F.order d))).card : ℝ≥0) /
        (Fintype.card (BitString width) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  rw [hcast]
  exact ENNReal.coe_le_coe.mpr (mem_card_filter_zmod_le (F.prime_order d).pos
    (ofBits (List.ofFn c) : ZMod (F.order d)))

private lemma replicatePMF_uniformList_eq_uniformOfFintype (qCount width : ℕ) :
    replicatePMF qCount (BitString.uniformList width) =
      PMF.map (fun h : Fin qCount → BitString width => List.ofFn fun i => List.ofFn (h i))
        (PMF.uniformOfFintype (Fin qCount → BitString width)) := by
  induction qCount with
  | zero =>
    ext x
    simp [replicatePMF, List.ofFn_zero]
  | succ q ih =>
    simp only [replicatePMF, ih]
    rw [uniformOfFintype_fin_succ]
    simp only [PMF.bind_map, PMF.map_bind, BitString.uniformList]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun hd _ => ?_
    dsimp only [Function.comp_def]
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext tl
    simp [List.ofFn_succ]

private lemma eval_replicate_sampleList_eq_uniformOfFintype (qCount width : ℕ) :
    ProbComp.eval (OracleComp.replicate qCount (BitString.sampleList width)) =
      PMF.map (fun h : Fin qCount → BitString width => List.ofFn fun i => List.ofFn (h i))
        (PMF.uniformOfFintype (Fin qCount → BitString width)) := by
  rw [eval_replicate_eq_replicatePMF]
  simpa [BitString.eval_sampleList] using
    replicatePMF_uniformList_eq_uniformOfFintype qCount width

private lemma frostForkPass_of_validIndex
    {isElem : F.Desc × List Bool → Bool}
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg : ℕ) (static : FROSTForkStatic F)
    (n : ℕ) (forgeIn : List Bool) (budget : ℕ)
    (s : BitString budget × List FROSTSimBundle)
    (hb : ∀ b ∈ s.2, b.1.length = static.2.2.2.1)
    (default : BitString static.2.2.2.1)
    (h : Fin (budget * (static.2.1 + 1) + 1) → BitString static.2.2.2.1)
    {j : Fin (budget * (static.2.1 + 1) + 1)}
    (hidx : (OracleComp.forkingAlgorithm default (budget * (static.2.1 + 1) + 1)
      (F.frostForkOracleProg isElem machine c deg static n forgeIn budget) s h).1 = some j) :
    ∃ resF,
      (F.frostForkPass isElem machine c deg static (n, forgeIn, List.ofFn s.1)
        (List.ofFn fun i => List.ofFn (h i), s.2)).eval = PMF.pure resF ∧
      resF.1 = j.val + 1 ∧
      (OracleComp.runWithAnswers default
        (F.frostForkOracleProg isElem machine c deg static n forgeIn budget s)
        (List.ofFn h)).1.2 = (resF.2.1, resF.2.2) := by
  obtain ⟨resF, hp, hvalid, hres⟩ := F.runWithAnswers_frostForkOracleProg_eq isElem machine c deg
    static n forgeIn budget s hb default h
  change OracleComp.validIndex _ _ _ = some j at hidx
  rw [hidx] at hvalid
  split_ifs at hvalid with hz
  · simp at hvalid
  · have hj : resF.1 = j.val + 1 := (Option.some.inj hvalid).symm
    exact ⟨resF, hp, hj, hres j.val hj⟩

private lemma frostFork_splice_payload_eq
    {isElem : F.Desc × List Bool → Bool}
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg : ℕ) (static : FROSTForkStatic F)
    (n : ℕ) (forgeIn : List Bool) (budget : ℕ)
    (s : BitString budget × List FROSTSimBundle)
    (default : BitString static.2.2.2.1)
    (h h' : Fin (budget * (static.2.1 + 1) + 1) → BitString static.2.2.2.1)
    {j : Fin (budget * (static.2.1 + 1) + 1)}
    (h1_idx : (OracleComp.forkingAlgorithm default (budget * (static.2.1 + 1) + 1)
      (F.frostForkOracleProg isElem machine c deg static n forgeIn budget) s h).1 = some j)
    (h2_idx : (OracleComp.forkingAlgorithm default (budget * (static.2.1 + 1) + 1)
      (F.frostForkOracleProg isElem machine c deg static n forgeIn budget) s
      (Forking.splice j h h')).1 = some j) :
    let prog := F.frostForkOracleProg isElem machine c deg static n forgeIn budget s
    let out₁ := OracleComp.runWithAnswers default prog (List.ofFn h)
    let out₂ := OracleComp.runWithAnswers default prog (List.ofFn (Forking.splice j h h'))
    out₁.1.2.1 = List.ofFn (h j) ∧
      out₂.1.2.1 = List.ofFn (Forking.splice j h h' j) ∧
      ∃ R msg₁ msg₂,
        F.encodeSchnorrVerify static.1 static.2.2.2.2.1 R out₁.1.2.1 out₁.1.2.2 = true ∧
        F.encodeSchnorrVerify static.1 static.2.2.2.2.1 R out₂.1.2.1 out₂.1.2.2 = true ∧
        F.frostSigPayload static.1 R static.2.2.2.2.1 msg₁ =
          F.frostSigPayload static.1 R static.2.2.2.2.1 msg₂ := by
  intro prog out₁ out₂
  have hagree : ∀ i < j.val,
      (List.ofFn h).getD i default = (List.ofFn (Forking.splice j h h')).getD i default := by
    intro i hi
    have hsp : Forking.splice j h h' ⟨i, hi.trans j.isLt⟩ = h ⟨i, hi.trans j.isLt⟩ := by
      simpa [Forking.splice, Fin.lt_def] using fun hle => False.elim (Nat.not_le_of_gt hi hle)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, List.getElem?_ofFn]
    simp [hi.trans j.isLt, hsp]
  have hqu : out₁.2[j.val]? = out₂.2[j.val]? :=
    runWithAnswers_queries_getElem?_eq_of_take default prog j.val _ _ hagree
  rcases F.runWithAnswers_frostForkOracleProg_addr isElem machine c deg static n
    forgeIn budget s default h h1_idx with ⟨hc₁, R₁, msg₁, hq1_mem, hv₁⟩
  rcases F.runWithAnswers_frostForkOracleProg_addr isElem machine c deg static n
    forgeIn budget s default (Forking.splice j h h') h2_idx with ⟨hc₂, R₂, msg₂, hq2_mem, hv₂⟩
  have hpayload : F.frostSigPayload static.1 R₁ static.2.2.2.2.1 msg₁ =
      F.frostSigPayload static.1 R₂ static.2.2.2.2.1 msg₂ :=
    Option.some.inj (hq1_mem.symm.trans (hqu.trans hq2_mem))
  have hR : R₁ = R₂ := (F.frostSigPayload_injective hpayload).2.1
  subst hR
  exact ⟨hc₁, hc₂, R₁, msg₁, msg₂, hv₁, hv₂, hpayload⟩

private lemma discreteLog_onTapes_unfold
    {isElem : F.Desc × List Bool → Bool} {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg : ℕ) (static : FROSTForkStatic F) (n : ℕ) (forgeIn : List Bool) (budget : ℕ)
    (s : BitString budget × List FROSTSimBundle) (default : BitString static.2.2.2.1)
    (h h' : Fin (budget * (static.2.1 + 1) + 1) → BitString static.2.2.2.1)
    (j : Fin (budget * (static.2.1 + 1) + 1))
    (out₁ out₂ : (Option ℕ × List Bool × List Bool) × List (List Bool))
    (hfork : Forking.onTapes
      (OracleComp.forkingAlgorithm default (budget * (static.2.1 + 1) + 1)
        (F.frostForkOracleProg isElem machine c deg static n forgeIn budget)) s h h' =
      some (j, out₁, out₂)) :
    let qCount := budget * (static.2.1 + 1) + 1
    let A := OracleComp.forkingAlgorithm default qCount
      (F.frostForkOracleProg isElem machine c deg static n forgeIn budget)
    (A s h).1 = some j ∧ (A s (Forking.splice j h h')).1 = some j ∧
    out₁ = OracleComp.runWithAnswers default
      (F.frostForkOracleProg isElem machine c deg static n forgeIn budget s) (List.ofFn h) ∧
    out₂ = OracleComp.runWithAnswers default
      (F.frostForkOracleProg isElem machine c deg static n forgeIn budget s)
      (List.ofFn (Forking.splice j h h')) := by
  dsimp only [Forking.onTapes] at hfork
  rcases hA1 : OracleComp.forkingAlgorithm default (budget * (static.2.1 + 1) + 1)
      (F.frostForkOracleProg isElem machine c deg static n forgeIn budget) s h with ⟨idx₁, r₁'⟩
  rw [hA1] at hfork
  cases idx₁ with
  | none => simp at hfork
  | some j₁ =>
    dsimp only at hfork
    rcases hA2 : OracleComp.forkingAlgorithm default (budget * (static.2.1 + 1) + 1)
        (F.frostForkOracleProg isElem machine c deg static n forgeIn budget) s
        (Forking.splice j₁ h h') with ⟨idx₂, r₂'⟩
    rw [hA2] at hfork
    split_ifs at hfork with hcond
    have hj_eq : j₁ = j := by simpa using congrArg (Option.map (·.1)) hfork
    have ho1 : r₁' = out₁ := by simpa using congrArg (Option.map (·.2.1)) hfork
    have ho2 : r₂' = out₂ := by simpa using congrArg (Option.map (·.2.2)) hfork
    rw [hj_eq] at hA1 hA2 hcond; rw [ho1] at hA1; rw [ho2] at hA2
    refine ⟨by rw [hA1], by rw [hA2, hcond.1], ?_, ?_⟩
    · simpa [OracleComp.forkingAlgorithm] using (congrArg Prod.snd hA1).symm
    · simpa [OracleComp.forkingAlgorithm] using (congrArg Prod.snd hA2).symm

private lemma discreteLog_extract_of_onTapes
    {isElem : F.Desc × List Bool → Bool}
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg : ℕ) (static : FROSTForkStatic F)
    (x : ZMod (F.order static.1))
    (hpk : static.2.2.2.2.1 = F.encode static.1 (x • F.generator static.1))
    (n : ℕ) (forgeIn : List Bool) (budget : ℕ)
    (coins : BitString budget) (simBundles : List FROSTSimBundle)
    (hb : ∀ b ∈ simBundles, b.1.length = static.2.2.2.1)
    (default : BitString static.2.2.2.1)
    (h h' : Fin (budget * (static.2.1 + 1) + 1) → BitString static.2.2.2.1)
    (j : Fin (budget * (static.2.1 + 1) + 1))
    (out₁ out₂ : (Option ℕ × List Bool × List Bool) × List (List Bool))
    (hfork : Forking.onTapes
      (OracleComp.forkingAlgorithm default (budget * (static.2.1 + 1) + 1)
        (F.frostForkOracleProg isElem machine c deg static n forgeIn budget))
      (coins, simBundles) h h' = some (j, out₁, out₂))
    (hc : (ofBits out₁.1.2.1 : ZMod (F.order static.1)) ≠
      (ofBits out₂.1.2.1 : ZMod (F.order static.1))) :
    let ans := List.ofFn fun i : Fin (budget * (static.2.1 + 1) + 1) => List.ofFn (h i)
    let ans' := List.ofFn fun i : Fin (budget * (static.2.1 + 1) + 1) => List.ofFn (h' i)
    ∃ r₁ r₂,
      ProbComp.eval (F.frostForkPass isElem machine c deg static
        (n, forgeIn, List.ofFn coins) (ans, simBundles)) = PMF.pure r₁ ∧
      ProbComp.eval (F.frostForkPass isElem machine c deg static
          (n, forgeIn, List.ofFn coins)
          (List.take (r₁.1 - 1) ans ++ List.drop (r₁.1 - 1) ans', simBundles)) = PMF.pure r₂ ∧
      (ofBits (F.frostForkOutput static.1 ans ans' r₁ r₂) :
        ZMod (F.order static.1)) = x := by
  intro ans ans'
  obtain ⟨h1_idx, h2_idx, hres1, hres2⟩ := F.discreteLog_onTapes_unfold machine c deg static n
    forgeIn budget (coins, simBundles) default h h' j out₁ out₂ hfork
  obtain ⟨hc₁, hc₂, R, msg₁, msg₂, hv₁, hv₂, hpayload⟩ :=
    F.frostFork_splice_payload_eq machine c deg static n forgeIn budget (coins, simBundles)
      default h h' h1_idx h2_idx
  rw [← hres1, hpk] at hv₁; rw [← hres2, hpk] at hv₂; rw [hpk] at hpayload
  have hextr := F.extractNat_cast_eq_of_encodeSchnorrVerify static.1 x hpayload hv₁ hv₂ hc
  obtain ⟨res₁, hp₁, hj₁_eq, hpair₁⟩ := F.frostForkPass_of_validIndex machine c deg static n
    forgeIn budget (coins, simBundles) hb default h h1_idx
  obtain ⟨res₂, hp₂, hj₂_eq, hpair₂⟩ := F.frostForkPass_of_validIndex machine c deg static n
    forgeIn budget (coins, simBundles) hb default (Forking.splice j h h') h2_idx
  have hsplice_ans : List.take (res₁.1 - 1) ans ++ List.drop (res₁.1 - 1) ans' =
      List.ofFn fun i => List.ofFn (Forking.splice j h h' i) := by
    rw [hj₁_eq, Nat.add_sub_cancel, ← Forking.ofFn_splice j (fun i => List.ofFn (h i)) _]
    congr 1; funext i; dsimp only [Forking.splice]; split_ifs <;> rfl
  refine ⟨res₁, res₂, hp₁, by rw [hsplice_ans, hp₂], ?_⟩
  have hne_ans : ans.getD (res₁.1 - 1) [] ≠ ans'.getD (res₁.1 - 1) [] := by
    rw [hj₁_eq, Nat.add_sub_cancel]
    have h1c : ans.getD j.val [] = out₁.1.2.1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [j.isLt, ↓reduceDIte, Option.getD_some]; rw [hres1]; exact hc₁.symm
    have h2c : ans'.getD j.val [] = out₂.1.2.1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [j.isLt, ↓reduceDIte, Option.getD_some]; rw [hres2, hc₂]; simp [Forking.splice]
    intro heq; apply hc; rw [← h1c, ← h2c, heq]
  rw [← hres1] at hpair₁; rw [← hres2] at hpair₂
  have hbool : (!res₁.1 == 0 && res₂.1 == res₁.1 &&
      !ans.getD (res₁.1 - 1) [] == ans'.getD (res₁.1 - 1) []) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
    exact ⟨⟨by omega, hj₂_eq.trans hj₁_eq.symm⟩, hne_ans⟩
  have hres_out : F.frostForkOutput static.1 ans ans' res₁ res₂ =
      (extractNat (F.order static.1) (ofBits out₁.1.2.1) (ofBits out₁.1.2.2)
        (ofBits out₂.1.2.1) (ofBits out₂.1.2.2)).bits := by
    simp only [frostForkOutput, hbool, ↓reduceIte,
      show res₁.2.1 = out₁.1.2.1 from by simpa using congrArg Prod.fst hpair₁.symm,
      show res₁.2.2 = out₁.1.2.2 from by simpa using congrArg Prod.snd hpair₁.symm,
      show res₂.2.1 = out₂.1.2.1 from by simpa using congrArg Prod.fst hpair₂.symm,
      show res₂.2.2 = out₂.1.2.2 from by simpa using congrArg Prod.snd hpair₂.symm]
  rw [hres_out, ofBits_bits]; exact hextr

private lemma runWith_forge_eq_runCoins
    {A : F.FROSTForger} (hA : A.IsPPT) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg : ℕ),
      (IsOraclePPTOn (encProd encBits encBits) encBits fun p =>
        machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2) ∧
      ∀ (n : ℕ) (forgeIn : List Bool) (Store : Type)
        (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle (A.forge n forgeIn) s =
          (BitString.uniformList
            (c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg)).bind fun coins =>
              ProbOracleComp.runWith oracle
                ((Decoder.bits.pair Decoder.bits).decode <$>
                  machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
                    (encProd encUnary encBits (n, forgeIn))) s := by
  obtain ⟨k, Control, hfin, machine, c, deg, hppt, hsaved⟩ := hA.2.exists_savedCoins
  refine ⟨k, Control, hfin, machine, c, deg, hppt, fun n forgeIn Store oracle s => ?_⟩
  have hmap := hsaved (n, forgeIn) Store oracle s
  rw [ProbOracleComp.runWith_map] at hmap
  have hinv : Function.LeftInverse (Decoder.bits.pair Decoder.bits).decode
      (encProd encBits encBits) :=
    (Decoder.bits.pair Decoder.bits).decode_enc
  have hcomp : ProbOracleComp.runWith oracle (A.forge n forgeIn) s =
      PMF.map (Prod.map (Decoder.bits.pair Decoder.bits).decode id)
        (PMF.map (Prod.map (encProd encBits encBits) id)
          (ProbOracleComp.runWith oracle (A.forge n forgeIn) s)) := by
    rw [PMF.map_comp]
    symm
    conv_rhs => rw [← PMF.map_id (ProbOracleComp.runWith oracle (A.forge n forgeIn) s)]
    congr 1
    funext ⟨x, st⟩
    dsimp only [Prod.map, Function.comp_def, id_eq]
    rw [hinv x]
  rw [hcomp, hmap, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  rw [ProbOracleComp.runWith_map]

private noncomputable def frostPostForge (d : F.Desc) (width : ℕ) (pk : List Bool) :
    ((List Bool × List Bool) × List (List Bool × BitString width) × List (List Bool)) → Game
  | ((msg, sig), ro, signedMsgs) =>
    if msg ∈ signedMsgs then pure false
    else (ProbOracleComp.runWith (frostLazyROM width)
      (F.frostVerifyWord d width pk msg sig) ro).bind fun (verified, _) => pure verified

private lemma frostHandler_closeTo_simHandler
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (n : ℕ) (d : F.Desc) (parties threshold width : ℕ)
    (pk : List Bool) (vks : List (List Bool)) (corrupt shares : List ℕ)
    (hval : frostCorruptValid parties threshold corrupt = true)
    (hvks : ∀ i < parties,
      vks.getD i [] = F.encode d ((shares.getD i 0 : ZMod (F.order d)) • F.generator d))
    {prog : WordOracleComp Bool (List Bool × List Bool)} {B : ℕ}
    (hqB : ProbOracleComp.IsQueryBounded prog B) :
    CloseTo
      ((ProbOracleComp.runWith (F.frostGameHandler isElem n d parties threshold width
        pk corrupt shares) prog ([], [])).bind (F.frostPostForge d width pk))
      ((ProbOracleComp.runWith (F.frostSimUnifHandler isElem d parties threshold width
        pk vks corrupt) prog ([], [])).bind (F.frostPostForge d width pk))
      ((B : ℝ≥0∞) * (((2 * parties : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) +
        ((2 * B ^ 2 * (parties + 1) : ℕ) : ℝ≥0∞) / F.order d) := by
  have h1 := F.closeTo_frostGameHandler_realUnif isElem n d parties threshold width
    pk corrupt shares hqB
  have h2 := F.closeTo_realUnif_simUnif hmem d parties threshold width pk vks corrupt shares
    hval hvks hqB
  exact (h1.trans h2).bind_left (F.frostPostForge d width pk)

private lemma isQueryBounded_decode_runCoins
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (coins input : List Bool) {B : ℕ} (hle : coins.length ≤ B) :
    ProbOracleComp.IsQueryBounded
      ((Decoder.bits.pair Decoder.bits).decode <$>
        machine.runCoins
          (fun op word => ProbOracleComp.query (spec := fun _ => List Bool) (op, word))
          coins input) B := by
  have h1 : ProbOracleComp.IsQueryBounded
      (machine.runCoins
        (fun op word => ProbOracleComp.query (spec := fun _ => List Bool) (op, word))
        coins input) coins.length := by
    simpa only [mul_one] using machine.isCostBounded_runCoins
      (cost := Sum.elim (fun _ => 0) (fun _ => 1))
      (fun op word => ProbOracleComp.query (spec := fun _ => List Bool) (op, word)) 1
      (fun op word => ProbOracleComp.IsQueryBounded.query (spec := fun _ => List Bool) (op, word))
      coins input
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr h1).mono hle

private lemma closeTo_apply_true {μ ν : PMF Bool} {ε : ENNReal} (h : CloseTo μ ν ε) :
    μ true ≤ ν true + ε := by
  simpa using h {true}

private lemma frostEufCmaGame_keyGen_closeTo
    (isElem : F.Desc × List Bool → Bool)
    (description : ℕ → F.Desc) (parties threshold width : ℕ → ℕ)
    (A : F.FROSTForger) (n : ℕ)
    (ht1 : 1 ≤ threshold n) (htp : threshold n ≤ parties n)
    (hpq : parties n < F.order (description n)) :
    CloseTo (F.frostEufCmaGame isElem description parties threshold width A n)
      ((A.chooseCorrupt n (description n)).eval.bind fun (corrupt, st1) =>
        if hv : frostCorruptValid (parties n) (threshold n) corrupt = true then
          (PMF.uniformOfFintype (ZMod (F.order (description n)))).bind fun sk =>
            (PMF.uniformOfFintype (Fin (threshold n - 1) →
              ZMod (F.order (description n)))).bind fun augShares =>
              let d := description n
              let p := parties n
              let t := threshold n
              let w := width n
              let e := F.evalAtNodesEquiv d ht1 htp hpq hv
              let tup :=
                F.frostKeyTupleOfPoly d p (polyOfFin (e.symm (equivocatedVec ht1 sk augShares)))
              let corruptShares := corrupt.map fun i => (i, tup.2.2.getD i 0)
              let forgeIn := encFROSTForgeInput
                { pk := tup.1, vks := tup.2.1, corruptShares := corruptShares, state := st1 }
              (ProbOracleComp.runWith (F.frostGameHandler isElem n d p t w tup.1 corrupt tup.2.2)
                (A.forge n forgeIn) ([], [])).bind (F.frostPostForge d w tup.1)
        else pure false)
      (↑(threshold n : ℝ≥0) / 2 ^ n) := by
  let d := description n
  let p := parties n
  let t := threshold n
  let w := width n
  have hkg : CloseTo (F.frostKeyGen n d p t).eval
      (PMF.map (fun coeff => F.frostKeyTupleOfPoly d p (polyOfFin coeff))
        (PMF.uniformOfFintype (Fin t → ZMod (F.order d))))
      ↑(↑t / 2 ^ n : ℝ≥0) := F.closeTo_frostKeyGen_uniform n d p t ht1
  refine CloseTo.bind_right (A.chooseCorrupt n d).eval fun ⟨corrupt, st1⟩ _ => ?_
  dsimp only
  split_ifs with hv
  · let k : List Bool × List (List Bool) × List ℕ → Game := fun tup =>
      (ProbOracleComp.runWith (F.frostGameHandler isElem n d p t w tup.1 corrupt tup.2.2)
        (A.forge n (encFROSTForgeInput
          ⟨tup.1, tup.2.1, corrupt.map fun i => (i, tup.2.2.getD i 0), st1⟩)) ([], [])).bind
        (F.frostPostForge d w tup.1)
    have heq_l :
        (do
          let key ← (F.frostKeyGen n d p t).eval
          let out ← ProbOracleComp.runWith
            (F.frostGameHandler isElem n d p t w key.1 corrupt key.2.2)
            (A.forge n (encFROSTForgeInput
              ⟨key.1, key.2.1, corrupt.map fun i => (i, key.2.2.getD i 0), st1⟩)) ([], [])
          if out.1.1 ∈ out.2.2 then pure false
          else do
            let v ← ProbOracleComp.runWith (frostLazyROM w)
              (F.frostVerifyWord d w key.1 out.1.1 out.1.2) out.2.1
            pure v.1) = (F.frostKeyGen n d p t).eval.bind k := by
      simp only [k, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]
      rfl
    have heq_e : (↑(↑t / 2 ^ n : ℝ≥0) : ℝ≥0∞) = ↑(threshold n : ℝ≥0) / 2 ^ n := by
      rw [ENNReal.coe_div (by positivity)]
      rfl
    have hbm := PMF.bind_map (PMF.uniformOfFintype (Fin t → ZMod (F.order d)))
      (fun coeff => F.frostKeyTupleOfPoly d p (polyOfFin coeff)) k
    simp only [Function.comp_def] at hbm
    have heq := hbm.trans (F.equivocated_frostKeyGen d ht1 htp hpq hv k)
    exact heq_l ▸ heq_e ▸ heq ▸ hkg.bind_left k
  · exact (CloseTo.refl _).mono (by simp)

private lemma frostForgeIn_coinBudget
    {description : ℕ → F.Desc}
    (hdesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {parties : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    {A : F.FROSTForger} (hA : A.IsPPT) (c deg : ℕ) :
    ∃ keyC keyD : ℕ, ∀ (n : ℕ)
      (sk : ZMod (F.order (description n))) (corrupt : List ℕ) (st1 : List Bool)
      (augSet augShares : List ℕ),
      (corrupt, st1) ∈ (A.chooseCorrupt n (description n)).eval.support →
      (∀ v ∈ augShares, v < F.order (description n)) →
      let d := description n
      let pk := F.encode d (sk • F.generator d)
      let vks := List.map (F.frostInterpVK d pk augSet augShares) (List.range (parties n))
      let forgeIn := encFROSTForgeInput
        { pk := pk, vks := vks,
          corruptShares := corrupt.zip (List.take corrupt.length augShares), state := st1 }
      c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg ≤
        savedCoinBudget c deg keyC keyD n := by
  obtain ⟨keyC, keyD, hkey⟩ := F.exists_forgeIn_length_bound hdesc hparties hA
  refine ⟨keyC, keyD, fun n sk corrupt st1 augSet augShares hmem_c hvals => ?_⟩
  let forgeIn := encFROSTForgeInput
    { pk := F.encode (description n) (sk • F.generator (description n)),
      vks := List.map (F.frostInterpVK (description n)
        (F.encode (description n) (sk • F.generator (description n))) augSet augShares)
        (List.range (parties n)),
      corruptShares := corrupt.zip (List.take corrupt.length augShares),
      state := st1 }
  have hlen : forgeIn.length ≤ keyC * (n + 1) ^ keyD :=
    hkey n sk corrupt st1 hmem_c augSet augShares hvals
  have h1 : (encProd encUnary encBits (n, forgeIn)).length + 1 ≤
      2 * n + 2 + keyC * (n + 1) ^ keyD := by
    rw [length_encProd]
    simp only [encUnary_apply, encBits_apply, List.length_replicate]
    omega
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 deg)

private lemma frostEufCmaGame_branch_closeTo
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) {p t w n budget c deg : ℕ} {corrupt : List ℕ}
    (ht1 : 1 ≤ t) (htp : t ≤ p) (hpq : p < F.order d)
    (hv : frostCorruptValid p t corrupt = true)
    {forgeFn : List Bool →
      ProbOracleComp (fun _ : Bool × List Bool => List Bool) (List Bool × List Bool)}
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hcoins : ∀ (forgeIn : List Bool) (Store : Type)
      (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (forgeFn forgeIn) s =
        (BitString.uniformList
          (c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg)).bind fun coins =>
            ProbOracleComp.runWith oracle
              ((Decoder.bits.pair Decoder.bits).decode <$>
                machine.runCoins
                  (fun op word => ProbOracleComp.query (spec := fun _ => List Bool) (op, word))
                  coins (encProd encUnary encBits (n, forgeIn))) s)
    (st1 : List Bool) (sk : ZMod (F.order d)) (augShares : Fin (t - 1) → ZMod (F.order d))
    (hforgel :
      let pk := F.encode d (sk • F.generator d)
      let shareVals := List.ofFn fun i => (augShares i).val
      let vks := List.map (F.frostInterpVK d pk (padCorruptIndices p t corrupt) shareVals)
        (List.range p)
      let forgeIn := encFROSTForgeInput
        { pk := pk, vks := vks,
          corruptShares := corrupt.zip (List.take corrupt.length shareVals), state := st1 }
      c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg ≤ budget) :
    let e := F.evalAtNodesEquiv d ht1 htp hpq hv
    let tup := F.frostKeyTupleOfPoly d p (polyOfFin (e.symm (equivocatedVec ht1 sk augShares)))
    let pk := F.encode d (sk • F.generator d)
    let shareVals := List.ofFn fun i => (augShares i).val
    let vks := List.map (F.frostInterpVK d pk (padCorruptIndices p t corrupt) shareVals)
      (List.range p)
    let forgeIn := encFROSTForgeInput
      { pk := pk, vks := vks,
        corruptShares := corrupt.zip (List.take corrupt.length shareVals), state := st1 }
    CloseTo
      ((ProbOracleComp.runWith (F.frostGameHandler isElem n d p t w tup.1 corrupt tup.2.2)
        (forgeFn (encFROSTForgeInput ⟨tup.1, tup.2.1,
          corrupt.map fun i => (i, tup.2.2.getD i 0), st1⟩))
        ([], [])).bind (F.frostPostForge d w tup.1))
      ((BitString.uniformList
          (c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg)).bind fun coins =>
        (ProbOracleComp.runWith (F.frostSimUnifHandler isElem d p t w pk vks corrupt)
          ((Decoder.bits.pair Decoder.bits).decode <$>
            machine.runCoins
              (fun op word => ProbOracleComp.query (spec := fun _ => List Bool) (op, word))
              coins (encProd encUnary encBits (n, forgeIn))) ([], [])).bind
          (F.frostPostForge d w pk))
      ((budget : ℝ≥0∞) * (((2 * p : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) +
        ((2 * budget ^ 2 * (p + 1) : ℕ) : ℝ≥0∞) / F.order d) := by
  intro e tup pk shareVals vks forgeIn
  have heq_vks := F.equivocated_vks_and_corruptShares d ht1 htp hpq hv sk augShares
  dsimp only at heq_vks
  let lhsIn := encFROSTForgeInput
    { pk := tup.1, vks := tup.2.1,
      corruptShares := corrupt.map fun i => (i, tup.2.2.getD i 0), state := st1 }
  have hforge_eq : lhsIn = forgeIn := by
    dsimp only [lhsIn, forgeIn, pk, vks, shareVals]; rw [heq_vks.1, heq_vks.2.1, heq_vks.2.2.1]
  have hforgel' : c * ((encProd encUnary encBits (n, lhsIn)).length + 1) ^ deg ≤ budget :=
    hforge_eq ▸ hforgel
  rw [hcoins lhsIn _ _ ([], []), PMF.bind_bind]
  have hvks : ∀ i < p, tup.2.1.getD i [] =
      F.encode d ((tup.2.2.getD i 0 : ZMod (F.order d)) • F.generator d) :=
    F.frostKeyTupleOfPoly_vks_getD d p _
  rw [← hforge_eq]
  dsimp only [pk, vks, shareVals]
  rw [← heq_vks.2.1, ← heq_vks.1]
  refine CloseTo.bind_right _ fun coins hcoins_mem => ?_
  have hclen : coins.length ≤ budget :=
    (BitString.length_of_mem_support_uniformList hcoins_mem).le.trans hforgel'
  exact F.frostHandler_closeTo_simHandler hmem n d p t w tup.1 tup.2.1 corrupt tup.2.2
    hv hvks (isQueryBounded_decode_runCoins machine coins _ hclen)

private lemma frostEufCmaGame_body_closeTo_equiv
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {description : ℕ → F.Desc}
    (hdesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {parties : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (threshold width : ℕ → ℕ)
    {A : F.FROSTForger} (hA : A.IsPPT)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg : ℕ)
    (hcoins : ∀ (n : ℕ) (forgeIn : List Bool) (Store : Type)
      (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (A.forge n forgeIn) s =
        (BitString.uniformList
          (c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg)).bind fun coins =>
            ProbOracleComp.runWith oracle
              ((Decoder.bits.pair Decoder.bits).decode <$>
                machine.runCoins
                  (fun op word => ProbOracleComp.query (spec := fun _ => List Bool) (op, word))
                  coins (encProd encUnary encBits (n, forgeIn))) s) :
    ∃ keyC keyD : ℕ, ∀ (n : ℕ),
      1 ≤ threshold n → threshold n ≤ parties n → parties n < F.order (description n) →
      (∀ (sk : ZMod (F.order (description n))) (corrupt : List ℕ) (st1 : List Bool)
        (augSet augShares : List ℕ),
        (corrupt, st1) ∈ (A.chooseCorrupt n (description n)).eval.support →
        (∀ v ∈ augShares, v < F.order (description n)) →
        let d := description n
        let pk := F.encode d (sk • F.generator d)
        let vks := List.map (F.frostInterpVK d pk augSet augShares) (List.range (parties n))
        let forgeIn := encFROSTForgeInput
          { pk := pk, vks := vks,
            corruptShares := corrupt.zip (List.take corrupt.length augShares), state := st1 }
        c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg ≤
          savedCoinBudget c deg keyC keyD n) ∧
      (F.frostEufCmaGame isElem description parties threshold width A n) true ≤
        ((A.chooseCorrupt n (description n)).eval.bind fun (corrupt, st1) =>
          if _hv : frostCorruptValid (parties n) (threshold n) corrupt = true then
            (PMF.uniformOfFintype (ZMod (F.order (description n)))).bind fun sk =>
              (PMF.uniformOfFintype (Fin (threshold n - 1) →
                ZMod (F.order (description n)))).bind fun augShares =>
                let d := description n
                let p := parties n
                let t := threshold n
                let w := width n
                let augSet := padCorruptIndices p t corrupt
                let pk := F.encode d (sk • F.generator d)
                let shareVals := List.ofFn fun i => (augShares i).val
                let vks := List.map (fun i => F.frostInterpVK d pk augSet shareVals i)
                  (List.range p)
                let corruptShares := corrupt.zip (List.take corrupt.length shareVals)
                let forgeIn := encFROSTForgeInput
                  { pk := pk, vks := vks, corruptShares := corruptShares, state := st1 }
                (BitString.uniformList
                  (c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg)).bind
                    fun coins =>
                      (ProbOracleComp.runWith
                        (F.frostSimUnifHandler isElem d p t w pk vks corrupt)
                        ((Decoder.bits.pair Decoder.bits).decode <$>
                          machine.runCoins
                            (fun op word =>
                              ProbOracleComp.query (spec := fun _ => List Bool) (op, word))
                            coins (encProd encUnary encBits (n, forgeIn))) ([], [])).bind
                        (F.frostPostForge d w pk)
          else pure false) true +
        (↑(threshold n : ℝ≥0) / 2 ^ n +
          ((savedCoinBudget c deg keyC keyD n : ℝ≥0∞) *
              (((2 * parties n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) +
            ((2 * (savedCoinBudget c deg keyC keyD n) ^ 2 * (parties n + 1) : ℕ) : ℝ≥0∞) /
              F.order (description n))) := by
  obtain ⟨keyC, keyD, hbudget⟩ := F.frostForgeIn_coinBudget hdesc hparties hA c deg
  refine ⟨keyC, keyD, fun n ht1 htp hpq => ⟨hbudget n, ?_⟩⟩
  let d := description n; let p := parties n; let t := threshold n; let w := width n
  let budget := savedCoinBudget c deg keyC keyD n
  refine closeTo_apply_true ((F.frostEufCmaGame_keyGen_closeTo isElem description parties
    threshold width A n ht1 htp hpq).trans ?_)
  refine CloseTo.bind_right (A.chooseCorrupt n d).eval fun ⟨corrupt, st1⟩ hmem_c => ?_
  dsimp only
  split_ifs with hv
  · refine CloseTo.bind_right _ fun sk _ => CloseTo.bind_right _ fun augShares _ => ?_
    have hvals : ∀ v ∈ List.ofFn (fun i => (augShares i).val), v < F.order d := by
      intro v hv_mem; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv_mem
      have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩; exact ZMod.val_lt _
    exact F.frostEufCmaGame_branch_closeTo hmem d ht1 htp hpq hv machine (hcoins := hcoins n)
      st1 sk augShares (hbudget n sk corrupt st1 (padCorruptIndices p t corrupt) _ hmem_c hvals)
  · exact (CloseTo.refl _).mono (by simp)

private lemma runWith_lift_runCoins {State α : Type}
    (handler : Bool × List Bool → StateT State PMF (List Bool))
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (f : List Bool → α) (coins inp : List Bool) (s : State) :
    ProbOracleComp.runWith handler
      (f <$> machine.runCoins
        (fun op word => ProbOracleComp.query (spec := fun _ => List Bool) (op, word))
        coins inp) s =
      ((OracleComp.interpret handler
        (machine.runCoins
          (fun op word => (OracleComp.query (op, word) :
            OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)))
          coins inp)).run s).map (Prod.map f id) := by
  have hlift :
      machine.runCoins
        (fun op word => ProbOracleComp.query (spec := fun _ => List Bool) (op, word)) coins inp =
      OracleComp.liftRight (machine.runCoins
        (fun op word => (OracleComp.query (op, word) :
          OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)))
        coins inp) := by
    rw [OracleComp.liftRight, OracleComp.substitute_eq_interpret]
    symm
    exact Turing.MultiTapePTM.interpret_runCoins
      (Query := Bool × List Bool)
      (spec := fun _ => List Bool)
      (target := probOracleSpec (fun _ : Bool × List Bool => List Bool))
      machine
      (fun op word => (OracleComp.query (op, word) :
        OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)))
      (fun q => OracleComp.query (spec := probOracleSpec (fun _ : Bool × List Bool => List Bool))
        (Sum.inr q))
      coins inp
  rw [ProbOracleComp.runWith_map, hlift]
  dsimp only [ProbOracleComp.runWith]
  rw [OracleComp.runWith_sumHandler_liftRight, OracleComp.runWith_eq_run_interpret]

private lemma simBundleUnif_length {d : F.Desc} {parties width budget : ℕ}
    {s₂ : List FROSTSimBundle}
    (hs₂ : s₂ ∈ (replicatePMF budget (F.simBundleUnif d parties width)).support) :
    ∀ b ∈ s₂, b.1.length = width := by
  induction budget generalizing s₂ with
  | zero =>
    change s₂ ∈ (PMF.pure ([] : List FROSTSimBundle)).support at hs₂
    rw [PMF.mem_support_pure_iff] at hs₂
    subst hs₂
    intro b hb; cases hb
  | succ k ih =>
    simp only [replicatePMF, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image]
      at hs₂
    rcases hs₂ with ⟨b0, hb0, tail, htail, rfl⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb_tail
    · simp only [simBundleUnif, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image]
        at hb0
      rcases hb0 with ⟨cSim, _, pairs, _, rfl⟩
      simp
    · exact ih htail b hb_tail

private lemma frostSimUnif_to_countingUniform
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) (p t w : ℕ)
    (pk : List Bool) (vks : List (List Bool)) (corrupt : List ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg n budget : ℕ) (forgeIn : List Bool)
    (hlen : c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg ≤ budget) :
    (BitString.uniformList
        (c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg)).bind
      (fun coins =>
        (ProbOracleComp.runWith (F.frostSimUnifHandler isElem d p t w pk vks corrupt)
          ((Decoder.bits.pair Decoder.bits).decode <$>
            machine.runCoins
              (fun op word => ProbOracleComp.query (spec := fun _ => List Bool) (op, word))
              coins (encProd encUnary encBits (n, forgeIn))) ([], [])).bind
          (F.frostPostForge d w pk)) =
    ((PMF.uniformOfFintype (BitString budget)).bind fun coinsVec =>
      (replicatePMF budget (F.simBundleUnif d p w)).map fun bundles =>
        (coinsVec, bundles)).bind
      (fun s =>
        ((OracleComp.interpret OracleComp.countingUniform
          (F.frostForkOracleProg isElem machine c deg (d, p, t, w, pk, vks, corrupt)
            n forgeIn budget s)).run 0).bind
          fun run =>
            PMF.pure
              (OracleComp.validIndex (budget * (p + 1) + 1) run.2 run.1.1).isSome) := by
  let inp := encProd encUnary encBits (n, forgeIn)
  rw [← BitString.uniformList_take hlen]
  simp only [BitString.uniformList, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun coinsVec => ?_)
  let coins := (List.ofFn coinsVec).take (c * (inp.length + 1) ^ deg)
  have hclen : coins.length ≤ budget :=
    (List.length_take_le (c * (inp.length + 1) ^ deg) (List.ofFn coinsVec)).trans hlen
  let progDet := machine.runCoins
    (fun op word => (OracleComp.query (op, word) :
      OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool))) coins inp
  have hqb : OracleComp.IsCostBounded (fun _ => 1) progDet budget := by
    have h1 := machine.isCostBounded_runCoins
      (fun op word => (OracleComp.query (op, word) :
        OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)))
      1 (fun op word => OracleComp.IsCostBounded.query (cost := fun _ => 1) (op, word)) coins inp
    rw [mul_one] at h1
    exact h1.mono hclen
  rw [runWith_lift_runCoins _ machine _ coins inp ([], []),
    F.interpret_frostSimUnifHandler_eq_pre hqb ([] : List (List Bool × BitString w)) [] []]
  simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind, List.nil_append, List.length_nil]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun bundles hb => ?_
  have hsim := F.simBundleUnif_length hb
  rw [F.countingUniform_frostForkOracleProg_eq isElem machine c deg
    (d, p, t, w, pk, vks, corrupt) n forgeIn budget (coinsVec, bundles) hsim]
  dsimp only [inp]
  refine congrArg _ (funext fun ⟨wOut, ro, signedMsgs, _⟩ => ?_)
  dsimp only [frostPostForge, Prod.map, id_eq]
  simp only [Probability.PMF.monad_pure_eq_pure, pmf_map_eq_bind]

private lemma pmf_map_bool_le_add {α : Type} (μ : PMF α) (P Q R : α → Bool)
    (h : ∀ a, P a = true → Q a = true ∨ R a = true) :
    (μ.map P) true ≤ (μ.map Q) true + (μ.map R) true := by
  simp only [pmf_map_eq_bind, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  rw [← mul_add]
  gcongr
  have ha := h a
  cases hP : P a <;> cases hQ : Q a <;> cases hR : R a <;> simp_all

private lemma replicatePMF_sampleExp_eq (n : ℕ) (d : F.Desc) (m : ℕ) :
    replicatePMF m ((ProbComp.eval (F.sampleExp n d)).map fun k => k % F.order d) =
      ProbComp.eval (List.map (· % F.order d) <$> OracleComp.replicate m (F.sampleExp n d)) := by
  rw [ProbComp.eval_map, eval_replicate_eq_replicatePMF]
  induction m with
  | zero => simp [replicatePMF]
  | succ k ih =>
    simp only [replicatePMF, List.map_cons, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
      at ih ⊢
    refine congrArg _ (funext fun x => ?_)
    simp only [ih, PMF.bind_bind, PMF.pure_bind]

private lemma replicatePMF_zmod_eq (d : F.Desc) (m : ℕ) :
    have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map
        (fun f => List.ofFn fun i => (f i).val) =
      replicatePMF m ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val) := by
  intro _
  induction m with
  | zero =>
    ext x
    simp [replicatePMF, List.ofFn_zero]
  | succ k ih =>
    simp only [replicatePMF, ← ih]
    rw [uniformOfFintype_fin_succ, PMF.map_bind, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun hd _ => ?_
    dsimp only [Function.comp_def]
    rw [PMF.map_comp]
    rw [PMF.map_comp]
    exact congrArg (fun φ => PMF.map φ (PMF.uniformOfFintype (Fin k → ZMod (F.order d))))
      (funext fun tl => by simp [List.ofFn_succ])

private lemma replicatePMF_sampleExp_closeTo_augShares (n : ℕ) (d : F.Desc) (m : ℕ) :
    have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    CloseTo
      ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map
        fun f => List.ofFn fun i => (f i).val)
      (ProbComp.eval
        (List.map (· % F.order d) <$> OracleComp.replicate m (F.sampleExp n d)))
      ((m : ℕ) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) := by
  intro _
  have hstep : CloseTo ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val)
      ((ProbComp.eval (F.sampleExp n d)).map fun k => k % F.order d)
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have h0 := (closeTo_sampleExp_zmod F n d).symm.map ZMod.val
    simpa only [PMF.map_comp, Function.comp_def, ZMod.val_natCast] using h0
  have hrep := closeTo_replicatePMF hstep m
  rw [F.replicatePMF_zmod_eq d m, ← F.replicatePMF_sampleExp_eq n d m]
  simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using hrep

private noncomputable def frostOuterFirst
    (description : ℕ → F.Desc) (parties threshold width : ℕ → ℕ) (A : F.FROSTForger)
    (n budget : ℕ) :
    PMF ((List ℕ × List Bool) × ZMod (F.order (description n)) ×
      (Fin (threshold n - 1) → ZMod (F.order (description n))) ×
      BitString budget × List FROSTSimBundle) :=
  (A.chooseCorrupt n (description n)).eval.bind fun c =>
    (PMF.uniformOfFintype (ZMod (F.order (description n)))).bind fun sk =>
      (PMF.uniformOfFintype (Fin (threshold n - 1) → ZMod (F.order (description n)))).bind
        fun augShares =>
          (PMF.uniformOfFintype (BitString budget)).bind fun coinsVec =>
            (replicatePMF budget (F.simBundleUnif (description n) (parties n) (width n))).map
              fun bundles => (c, sk, augShares, coinsVec, bundles)

private noncomputable def frostOuterProg (isElem : F.Desc × List Bool → Bool)
    (description : ℕ → F.Desc) (parties threshold width : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg n budget : ℕ)
    (s : (List ℕ × List Bool) × ZMod (F.order (description n)) ×
      (Fin (threshold n - 1) → ZMod (F.order (description n))) ×
      BitString budget × List FROSTSimBundle) :
    OracleComp (fun _ : List Bool => BitString (width n)) (Option ℕ × List Bool × List Bool) :=
  let (cs, sk, augShares, coinsVec, bundles) := s
  let d := description n
  let p := parties n
  let t := threshold n
  let w := width n
  if frostCorruptValid p t cs.1 = true then
    let augSet := padCorruptIndices p t cs.1
    let pk := F.encode d (sk • F.generator d)
    let shareVals := List.ofFn fun i => (augShares i).val
    let vks := List.map (fun i => F.frostInterpVK d pk augSet shareVals i) (List.range p)
    let corruptShares := cs.1.zip (List.take cs.1.length shareVals)
    let forgeIn := encFROSTForgeInput ⟨pk, vks, corruptShares, cs.2⟩
    let static : FROSTForkStatic F := (d, p, t, w, pk, vks, cs.1)
    F.frostForkOracleProg isElem machine c deg static n forgeIn budget (coinsVec, bundles)
  else
    pure (none, [], [])

private lemma frostOuterProg_isQueryBounded (isElem : F.Desc × List Bool → Bool)
    (description : ℕ → F.Desc) (parties threshold width : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg n budget : ℕ) (s) :
    (F.frostOuterProg isElem description parties threshold width
      machine c deg n budget s).IsQueryBounded (budget * (parties n + 1) + 1) := by
  rcases s with ⟨⟨corrupt, st1⟩, sk, augShares, coinsVec, bundles⟩
  dsimp only [frostOuterProg]
  split_ifs
  · exact F.isQueryBounded_frostForkOracleProg isElem machine c deg _ n _ budget _
  · exact OracleComp.IsCostBounded.pure _ _

private lemma frostOuterProg_addr (isElem : F.Desc × List Bool → Bool)
    (description : ℕ → F.Desc) (parties threshold width : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg n budget : ℕ) (default : BitString (width n))
    (s) (h : Fin (budget * (parties n + 1) + 1) → BitString (width n))
    {j : Fin (budget * (parties n + 1) + 1)} :
    (OracleComp.forkingAlgorithm default (budget * (parties n + 1) + 1)
      (F.frostOuterProg isElem description parties threshold width machine c deg n budget)
      s h).1 = some j →
    (OracleComp.forkingAlgorithm default (budget * (parties n + 1) + 1)
      (F.frostOuterProg isElem description parties threshold width machine c deg n budget)
      s h).2.1.2.1 = List.ofFn (h j) := by
  rcases s with ⟨⟨corrupt, st1⟩, sk, augShares, coinsVec, bundles⟩
  dsimp only [OracleComp.forkingAlgorithm, frostOuterProg]
  split_ifs with hv
  · intro hj
    let augSet := padCorruptIndices (parties n) (threshold n) corrupt
    let pk := F.encode (description n) (sk • F.generator (description n))
    let shareVals := List.ofFn fun i => (augShares i).val
    let vks := List.map (fun i => F.frostInterpVK (description n) pk augSet shareVals i)
      (List.range (parties n))
    let forgeIn := encFROSTForgeInput
      ⟨pk, vks, corrupt.zip (List.take corrupt.length shareVals), st1⟩
    let static : FROSTForkStatic F :=
      (description n, parties n, threshold n, width n, pk, vks, corrupt)
    exact (F.runWithAnswers_frostForkOracleProg_addr isElem machine c deg static n forgeIn
      budget (coinsVec, bundles) default h hj).1
  · simp [OracleComp.validIndex]

private lemma frostOuterFork_neq_le_idealDL
    (isElem : F.Desc × List Bool → Bool)
    (description : ℕ → F.Desc) (parties threshold width : ℕ → ℕ) (A : F.FROSTForger)
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg keyC keyD n : ℕ) (default : BitString (width n)) :
    let budget := savedCoinBudget c deg keyC keyD n
    let qCount := budget * (parties n + 1) + 1
    let d := description n
    let Aouter := OracleComp.forkingAlgorithm default qCount
      (F.frostOuterProg isElem description parties threshold width machine c deg n budget)
    (PMF.map (Option.any fun x => decide ((ofBits x.2.1.1.2.1 : ZMod (F.order d)) ≠
        (ofBits x.2.2.1.2.1 : ZMod (F.order d))))
      (Forking.fork (F.frostOuterFirst description parties threshold width A n budget) Aouter))
        true ≤
    ((A.chooseCorrupt n d).eval.bind fun (corrupt, st1) =>
      if frostCorruptValid (parties n) (threshold n) corrupt = true then
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk =>
          (PMF.uniformOfFintype (Fin (threshold n - 1) → ZMod (F.order d))).bind fun augShares =>
            (PMF.uniformOfFintype (BitString budget)).bind fun coinsVec =>
              (PMF.uniformOfFintype (Fin qCount → BitString (width n))).bind fun h =>
                (PMF.uniformOfFintype (Fin qCount → BitString (width n))).bind fun h' =>
                  (replicatePMF budget (F.simBundleUnif d (parties n) (width n))).bind
                    fun bundles =>
                      let p := parties n
                      let augSet := padCorruptIndices p (threshold n) corrupt
                      let pk := F.encode d (sk • F.generator d)
                      let shareVals := List.ofFn fun i => (augShares i).val
                      let vks := List.map (fun i => F.frostInterpVK d pk augSet shareVals i)
                        (List.range p)
                      let corruptShares := corrupt.zip (List.take corrupt.length shareVals)
                      let forgeIn := encFROSTForgeInput ⟨pk, vks, corruptShares, st1⟩
                      let static : FROSTForkStatic F :=
                        (d, p, threshold n, width n, pk, vks, corrupt)
                      let ans := List.ofFn fun i => List.ofFn (h i)
                      let ans' := List.ofFn fun i => List.ofFn (h' i)
                      (ProbComp.eval (F.frostForkPass isElem machine c deg static
                          (n, forgeIn, List.ofFn coinsVec) (ans, bundles))).bind fun r₁ =>
                        (ProbComp.eval (F.frostForkPass isElem machine c deg static
                            (n, forgeIn, List.ofFn coinsVec)
                            (ans.take (r₁.1 - 1) ++ ans'.drop (r₁.1 - 1), bundles))).bind
                          fun r₂ =>
                            PMF.pure (decide ((ofBits (F.frostForkOutput d ans ans' r₁ r₂) :
                              ZMod (F.order d)) = sk))
      else pure false) true := by
  intro budget qCount d Aouter
  simp only [Forking.fork, frostOuterFirst, pmf_map_eq_bind,
    Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨corrupt, st1⟩ _ => ?_
  by_cases hv : frostCorruptValid (parties n) (threshold n) corrupt = true
  · simp only [hv, ↓reduceIte]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun sk _ => ?_
    refine Probability.PMF.bind_apply_mono_on_support _ true fun augShares _ => ?_
    refine Probability.PMF.bind_apply_mono_on_support _ true fun coinsVec _ => ?_
    rw [PMF.bind_comm (replicatePMF budget _)]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun h _ => ?_
    rw [PMF.bind_comm (replicatePMF budget _)]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun h' _ => ?_
    refine Probability.PMF.bind_apply_mono_on_support _ true fun bundles hbun => ?_
    have hsim := F.simBundleUnif_length hbun
    rcases hf : Forking.onTapes Aouter
        ((corrupt, st1), sk, augShares, coinsVec, bundles) h h' with _ | ⟨j, out₁, out₂⟩
    · simp
    · simp only [Option.any_some]
      by_cases hc : (ofBits out₁.1.2.1 : ZMod (F.order d)) = (ofBits out₂.1.2.1 : ZMod (F.order d))
      · simp [hc]
      · simp only [ne_eq, hc, not_false_eq_true, decide_true, PMF.pure_apply, ↓reduceIte]
        let augSet := padCorruptIndices (parties n) (threshold n) corrupt
        let pk := F.encode d (sk • F.generator d)
        let shareVals := List.ofFn fun i => (augShares i).val
        let vks := List.map (fun i => F.frostInterpVK d pk augSet shareVals i)
          (List.range (parties n))
        let corruptShares := corrupt.zip (List.take corrupt.length shareVals)
        let forgeIn := encFROSTForgeInput ⟨pk, vks, corruptShares, st1⟩
        let static : FROSTForkStatic F :=
          (d, parties n, threshold n, width n, pk, vks, corrupt)
        have hf' : Forking.onTapes (OracleComp.forkingAlgorithm default qCount
            (F.frostForkOracleProg isElem machine c deg static n forgeIn budget))
            (coinsVec, bundles) h h' = some (j, out₁, out₂) := by
          dsimp only [Aouter, Forking.onTapes, OracleComp.forkingAlgorithm, frostOuterProg,
            static, forgeIn, corruptShares, vks, shareVals, pk, augSet] at hf ⊢
          simpa only [hv, ↓reduceIte] using hf
        obtain ⟨r₁, r₂, hr₁, hr₂, hex⟩ := F.discreteLog_extract_of_onTapes machine c deg static
          sk rfl n forgeIn budget coinsVec bundles hsim default h h' j out₁ out₂ hf' hc
        rw [hr₁, PMF.pure_bind, hr₂, PMF.pure_bind, hex]
        simp
  · dsimp only [Aouter, Forking.onTapes, OracleComp.forkingAlgorithm, frostOuterProg,
      OracleComp.validIndex, OracleComp.forkNamedPosition]
    simp [hv, OracleComp.runWithAnswers_pure]

private lemma frostOuterFork_idealDL_branch_closeTo
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) (p t w : ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg n budget qCount : ℕ) (corrupt : List ℕ) (st1 : List Bool) :
    let ε₁ : ℝ≥0 := ((t - 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)
    let ε₂ : ℝ≥0 := (budget : ℝ≥0) * (((2 * p : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk =>
        (PMF.uniformOfFintype (Fin (t - 1) → ZMod (F.order d))).bind fun augShares =>
          (PMF.uniformOfFintype (BitString budget)).bind fun coinsVec =>
            (PMF.uniformOfFintype (Fin qCount → BitString w)).bind fun h =>
              (PMF.uniformOfFintype (Fin qCount → BitString w)).bind fun h' =>
                (replicatePMF budget (F.simBundleUnif d p w)).bind fun bundles =>
                  let augSet := padCorruptIndices p t corrupt
                  let pk := F.encode d (sk • F.generator d)
                  let shareVals := List.ofFn fun i => (augShares i).val
                  let vks := List.map (fun i => F.frostInterpVK d pk augSet shareVals i)
                    (List.range p)
                  let corruptShares := corrupt.zip (List.take corrupt.length shareVals)
                  let forgeIn := encFROSTForgeInput ⟨pk, vks, corruptShares, st1⟩
                  let static : FROSTForkStatic F := (d, p, t, w, pk, vks, corrupt)
                  let ans := List.ofFn fun i => List.ofFn (h i)
                  let ans' := List.ofFn fun i => List.ofFn (h' i)
                  (ProbComp.eval (F.frostForkPass isElem machine c deg static
                      (n, forgeIn, List.ofFn coinsVec) (ans, bundles))).bind fun r₁ =>
                    (ProbComp.eval (F.frostForkPass isElem machine c deg static
                        (n, forgeIn, List.ofFn coinsVec)
                        (ans.take (r₁.1 - 1) ++ ans'.drop (r₁.1 - 1), bundles))).bind
                      fun r₂ =>
                        PMF.pure (decide ((ofBits (F.frostForkOutput d ans ans' r₁ r₂) :
                          ZMod (F.order d)) = sk)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk =>
        (ProbComp.eval
            (List.map (· % F.order d) <$>
              OracleComp.replicate (t - 1) (F.sampleExp n d))).bind fun shareVals =>
          (PMF.uniformOfFintype (BitString budget)).bind fun coinsVec =>
            (PMF.uniformOfFintype (Fin qCount → BitString w)).bind fun h =>
              (PMF.uniformOfFintype (Fin qCount → BitString w)).bind fun h' =>
                (ProbComp.eval (OracleComp.replicate budget
                    (F.frostSampleSimBundle n d p w))).bind fun bundles =>
                  let augSet := padCorruptIndices p t corrupt
                  let pk := F.encode d (sk • F.generator d)
                  let vks := List.map (fun i => F.frostInterpVK d pk augSet shareVals i)
                    (List.range p)
                  let corruptShares := corrupt.zip (List.take corrupt.length shareVals)
                  let forgeIn := encFROSTForgeInput ⟨pk, vks, corruptShares, st1⟩
                  let static : FROSTForkStatic F := (d, p, t, w, pk, vks, corrupt)
                  let ans := List.ofFn fun i => List.ofFn (h i)
                  let ans' := List.ofFn fun i => List.ofFn (h' i)
                  (ProbComp.eval (F.frostForkPass isElem machine c deg static
                      (n, forgeIn, List.ofFn coinsVec) (ans, bundles))).bind fun r₁ =>
                    (ProbComp.eval (F.frostForkPass isElem machine c deg static
                        (n, forgeIn, List.ofFn coinsVec)
                        (ans.take (r₁.1 - 1) ++ ans'.drop (r₁.1 - 1), bundles))).bind
                      fun r₂ =>
                        PMF.pure (decide ((ofBits (F.frostForkOutput d ans ans' r₁ r₂) :
                          ZMod (F.order d)) = sk)))
      ((ε₁ + ε₂ : ℝ≥0) : ℝ≥0∞) := by
  intro ε₁ ε₂
  refine CloseTo.bind_right _ fun sk _ => ?_
  have hshares := F.replicatePMF_sampleExp_closeTo_augShares n d (t - 1)
  have hsim := closeTo_replicatePMF (F.closeTo_frostSampleSimBundle n d p w) budget
  rw [← eval_replicate_eq_replicatePMF] at hsim
  have heq_sim : ((budget : ℝ≥0) * (((2 * p : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      (ε₂ : ℝ≥0∞) := by simp [ε₂, div_eq_mul_inv]
  have heq_e : (((t - 1 : ℕ) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) + ↑ε₂ = ↑(ε₁ + ε₂) := by
    simp [ε₁, ε₂, ENNReal.coe_add]
  have hclose : CloseTo
      (((PMF.uniformOfFintype (Fin (t - 1) → ZMod (F.order d))).map
          fun f => List.ofFn fun i => (f i).val).bind fun shareVals =>
        (PMF.uniformOfFintype (BitString budget)).bind fun coinsVec =>
          (PMF.uniformOfFintype (Fin qCount → BitString w)).bind fun h =>
            (PMF.uniformOfFintype (Fin qCount → BitString w)).bind fun h' =>
              (replicatePMF budget (F.simBundleUnif d p w)).bind fun bundles =>
                let augSet := padCorruptIndices p t corrupt
                let pk := F.encode d (sk • F.generator d)
                let vks := List.map (fun i => F.frostInterpVK d pk augSet shareVals i)
                  (List.range p)
                let corruptShares := corrupt.zip (List.take corrupt.length shareVals)
                let forgeIn := encFROSTForgeInput ⟨pk, vks, corruptShares, st1⟩
                let static : FROSTForkStatic F := (d, p, t, w, pk, vks, corrupt)
                let ans := List.ofFn fun i => List.ofFn (h i)
                let ans' := List.ofFn fun i => List.ofFn (h' i)
                (ProbComp.eval (F.frostForkPass isElem machine c deg static
                    (n, forgeIn, List.ofFn coinsVec) (ans, bundles))).bind fun r₁ =>
                  (ProbComp.eval (F.frostForkPass isElem machine c deg static
                      (n, forgeIn, List.ofFn coinsVec)
                      (ans.take (r₁.1 - 1) ++ ans'.drop (r₁.1 - 1), bundles))).bind
                    fun r₂ =>
                      PMF.pure (decide ((ofBits (F.frostForkOutput d ans ans' r₁ r₂) :
                        ZMod (F.order d)) = sk)))
      _ ((↑((t - 1 : ℕ) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) + ↑ε₂) :=
    CloseTo.bind hshares fun shareVals _ =>
      CloseTo.bind_right _ fun coinsVec _ =>
        CloseTo.bind_right _ fun h _ =>
          CloseTo.bind_right _ fun h' _ =>
            (heq_sim ▸ hsim).symm.bind_left _
  rw [heq_e] at hclose
  rw [PMF.bind_map] at hclose
  exact hclose

private lemma discreteLogGame_frostDiscreteLogAdversary_eq
    (isElem : F.Desc × List Bool → Bool)
    (description : ℕ → F.Desc) (parties threshold width : ℕ → ℕ) (A : F.FROSTForger)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg keyC keyD n : ℕ) :
    let budget := savedCoinBudget c deg keyC keyD n
    let qCount := budget * (parties n + 1) + 1
    let d := description n
    F.discreteLogGame (fun m => PMF.pure (description m))
      (F.frostDiscreteLogAdversary isElem parties threshold width A machine c deg keyC keyD) n =
      (A.chooseCorrupt n d).eval.bind fun (corrupt, st1) =>
        if frostCorruptValid (parties n) (threshold n) corrupt = true then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk =>
            (ProbComp.eval (List.map (· % F.order d) <$>
              OracleComp.replicate (threshold n - 1) (F.sampleExp n d))).bind fun shareVals =>
              (PMF.uniformOfFintype (BitString budget)).bind fun coinsVec =>
                (PMF.uniformOfFintype (Fin qCount → BitString (width n))).bind fun h =>
                  (PMF.uniformOfFintype (Fin qCount → BitString (width n))).bind fun h' =>
                    (ProbComp.eval (OracleComp.replicate budget
                        (F.frostSampleSimBundle n d (parties n) (width n)))).bind fun bundles =>
                      let p := parties n
                      let augSet := padCorruptIndices p (threshold n) corrupt
                      let pk := F.encode d (sk • F.generator d)
                      let vks := List.map (fun i => F.frostInterpVK d pk augSet shareVals i)
                        (List.range p)
                      let corruptShares := corrupt.zip (List.take corrupt.length shareVals)
                      let forgeIn := encFROSTForgeInput ⟨pk, vks, corruptShares, st1⟩
                      let static : FROSTForkStatic F :=
                        (d, p, threshold n, width n, pk, vks, corrupt)
                      let ans := List.ofFn fun i => List.ofFn (h i)
                      let ans' := List.ofFn fun i => List.ofFn (h' i)
                      (ProbComp.eval (F.frostForkPass isElem machine c deg static
                          (n, forgeIn, List.ofFn coinsVec) (ans, bundles))).bind fun r₁ =>
                        (ProbComp.eval (F.frostForkPass isElem machine c deg static
                            (n, forgeIn, List.ofFn coinsVec)
                            (ans.take (r₁.1 - 1) ++ ans'.drop (r₁.1 - 1), bundles))).bind
                          fun r₂ => PMF.pure (decide
                            ((ofBits (F.frostForkOutput d ans ans' r₁ r₂) : ZMod (F.order d)) = sk))
        else
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk =>
            PMF.pure (decide ((ofBits ([] : List Bool) : ZMod (F.order d)) = sk)) := by
  dsimp only [discreteLogGame, frostDiscreteLogAdversary]
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    PMF.pure_bind, ProbComp.eval_bind, PMF.bind_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun ⟨corrupt, st1⟩ => ?_)
  by_cases hv : frostCorruptValid (parties n) (threshold n) corrupt = true
  · simp only [hv, ↓reduceIte]
    refine congrArg _ (funext fun sk => ?_)
    simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      BitString.uniformList, eval_replicate_sampleList_eq_uniformOfFintype, pmf_map_eq_bind,
      PMF.bind_bind, PMF.pure_bind]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    change (PMF.uniformOfFintype (ZMod (F.order (description n)))).bind (fun sk =>
        (ProbComp.eval (pure ([] : List Bool))).bind fun guess =>
          PMF.pure (decide ((ofBits guess : ZMod (F.order (description n))) = sk))) = _
    simp only [ProbComp.eval_pure, PMF.pure_bind]

private lemma frostOuterFork_idealDL_le_dlGame
    (isElem : F.Desc × List Bool → Bool)
    (description : ℕ → F.Desc) (parties threshold width : ℕ → ℕ) (A : F.FROSTForger)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg keyC keyD n : ℕ) :
    let budget := savedCoinBudget c deg keyC keyD n
    let qCount := budget * (parties n + 1) + 1
    let d := description n
    ((A.chooseCorrupt n d).eval.bind fun (corrupt, st1) =>
      if frostCorruptValid (parties n) (threshold n) corrupt = true then
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk =>
          (PMF.uniformOfFintype (Fin (threshold n - 1) → ZMod (F.order d))).bind fun augShares =>
            (PMF.uniformOfFintype (BitString budget)).bind fun coinsVec =>
              (PMF.uniformOfFintype (Fin qCount → BitString (width n))).bind fun h =>
                (PMF.uniformOfFintype (Fin qCount → BitString (width n))).bind fun h' =>
                  (replicatePMF budget (F.simBundleUnif d (parties n) (width n))).bind
                    fun bundles =>
                      let p := parties n
                      let augSet := padCorruptIndices p (threshold n) corrupt
                      let pk := F.encode d (sk • F.generator d)
                      let shareVals := List.ofFn fun i => (augShares i).val
                      let vks := List.map (fun i => F.frostInterpVK d pk augSet shareVals i)
                        (List.range p)
                      let corruptShares := corrupt.zip (List.take corrupt.length shareVals)
                      let forgeIn := encFROSTForgeInput ⟨pk, vks, corruptShares, st1⟩
                      let static : FROSTForkStatic F :=
                        (d, p, threshold n, width n, pk, vks, corrupt)
                      let ans := List.ofFn fun i => List.ofFn (h i)
                      let ans' := List.ofFn fun i => List.ofFn (h' i)
                      (ProbComp.eval (F.frostForkPass isElem machine c deg static
                          (n, forgeIn, List.ofFn coinsVec) (ans, bundles))).bind fun r₁ =>
                        (ProbComp.eval (F.frostForkPass isElem machine c deg static
                            (n, forgeIn, List.ofFn coinsVec)
                            (ans.take (r₁.1 - 1) ++ ans'.drop (r₁.1 - 1), bundles))).bind
                          fun r₂ =>
                            PMF.pure (decide ((ofBits (F.frostForkOutput d ans ans' r₁ r₂) :
                              ZMod (F.order d)) = sk))
      else pure false) true ≤
      (F.discreteLogGame (fun m => PMF.pure (description m))
        (F.frostDiscreteLogAdversary isElem parties threshold width A machine c deg keyC keyD)
        n) true +
      ↑(((threshold n - 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
        (budget : ℝ≥0) * (((2 * parties n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
  rw [F.discreteLogGame_frostDiscreteLogAdversary_eq isElem description parties threshold width A
    machine c deg keyC keyD n]
  refine Probability.PMF.bind_apply_le_add_const_on_support _ true ?_
  rintro ⟨corrupt, st1⟩ _
  dsimp only
  split_ifs with hv
  · exact closeTo_apply_true
      (F.frostOuterFork_idealDL_branch_closeTo isElem (description n) (parties n) (threshold n)
        (width n) machine c deg n (savedCoinBudget c deg keyC keyD n)
        (savedCoinBudget c deg keyC keyD n * (parties n + 1) + 1) corrupt st1)
  · simp only [Probability.PMF.monad_pure_eq_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      zero_le]

private lemma frostEufCmaGame_acc_le_counting
    (isElem : F.Desc × List Bool → Bool) (description : ℕ → F.Desc)
    (parties threshold width : ℕ → ℕ) (A : F.FROSTForger)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg keyC keyD n : ℕ)
    (hbudget : ∀ (sk : ZMod (F.order (description n))) (corrupt : List ℕ) (st1 : List Bool)
      (augSet augShares : List ℕ),
      (corrupt, st1) ∈ (A.chooseCorrupt n (description n)).eval.support →
      (∀ v ∈ augShares, v < F.order (description n)) →
      let d := description n
      let pk := F.encode d (sk • F.generator d)
      let vks := List.map (F.frostInterpVK d pk augSet augShares) (List.range (parties n))
      let forgeIn := encFROSTForgeInput
        { pk := pk, vks := vks, corruptShares := corrupt.zip (List.take corrupt.length augShares),
          state := st1 }
      c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg ≤
        savedCoinBudget c deg keyC keyD n) :
    let budget := savedCoinBudget c deg keyC keyD n
    let qCount := budget * (parties n + 1) + 1
    ((A.chooseCorrupt n (description n)).eval.bind fun (corrupt, st1) =>
      if _hv : frostCorruptValid (parties n) (threshold n) corrupt = true then
        (PMF.uniformOfFintype (ZMod (F.order (description n)))).bind fun sk =>
          (PMF.uniformOfFintype (Fin (threshold n - 1) →
            ZMod (F.order (description n)))).bind fun augShares =>
            let d := description n; let p := parties n; let t := threshold n; let w := width n
            let augSet := padCorruptIndices p t corrupt
            let pk := F.encode d (sk • F.generator d)
            let shareVals := List.ofFn fun i => (augShares i).val
            let vks := List.map (fun i => F.frostInterpVK d pk augSet shareVals i) (List.range p)
            let forgeIn := encFROSTForgeInput
              { pk := pk, vks := vks,
                corruptShares := corrupt.zip (List.take corrupt.length shareVals), state := st1 }
            (BitString.uniformList
              (c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg)).bind
              fun coins =>
                (ProbOracleComp.runWith (F.frostSimUnifHandler isElem d p t w pk vks corrupt)
                  ((Decoder.bits.pair Decoder.bits).decode <$>
                    machine.runCoins
                      (fun op word => ProbOracleComp.query (spec := fun _ => List Bool) (op, word))
                      coins (encProd encUnary encBits (n, forgeIn))) ([], [])).bind
                  (F.frostPostForge d w pk)
      else pure false) true ≤
      ((F.frostOuterFirst description parties threshold width A n budget).bind
        fun s => ((OracleComp.interpret OracleComp.countingUniform
          (F.frostOuterProg isElem description parties threshold width machine c deg n budget
            s)).run 0).bind fun run =>
          PMF.pure (OracleComp.validIndex qCount run.2 run.1.1).isSome) true := by
  intro budget qCount
  dsimp only [frostOuterFirst]; simp only [PMF.bind_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨corrupt, st1⟩ hmem_c => ?_
  dsimp only; split_ifs with hv
  · refine Probability.PMF.bind_apply_mono_on_support _ true fun sk _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun augShares _ => ?_
    have hvals : ∀ v ∈ List.ofFn (fun i => (augShares i).val), v < F.order (description n) := by
      intro v hv_mem; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv_mem
      have : NeZero (F.order (description n)) := ⟨(F.prime_order _).ne_zero⟩; exact ZMod.val_lt _
    let augSet := padCorruptIndices (parties n) (threshold n) corrupt
    let pk := F.encode (description n) (sk • F.generator (description n))
    let shareVals := List.ofFn fun i => (augShares i).val
    let vks := List.map (fun i => F.frostInterpVK (description n) pk augSet shareVals i)
      (List.range (parties n))
    let forgeIn := encFROSTForgeInput
      ⟨pk, vks, corrupt.zip (List.take corrupt.length shareVals), st1⟩
    have hsim := F.frostSimUnif_to_countingUniform isElem (description n) (parties n) (threshold n)
      (width n) pk vks corrupt machine c deg n budget forgeIn
      (hbudget sk corrupt st1 augSet shareVals hmem_c hvals)
    have heq_out :
        (((PMF.uniformOfFintype (BitString budget)).bind fun coinsVec =>
          PMF.map (fun bundles => (coinsVec, bundles))
            (replicatePMF budget (F.simBundleUnif (description n) (parties n) (width n)))).bind
          fun s =>
            ((OracleComp.interpret OracleComp.countingUniform
                  (F.frostForkOracleProg isElem machine c deg
                    (description n, parties n, threshold n, width n, pk, vks, corrupt)
                    n forgeIn budget s)).run 0).bind
              fun run =>
                PMF.pure (OracleComp.validIndex (budget * (parties n + 1) + 1)
                  run.2 run.1.1).isSome) =
        (PMF.uniformOfFintype (BitString budget)).bind fun coinsVec =>
          ((replicatePMF budget (F.simBundleUnif (description n) (parties n) (width n))).map
            fun bundles => ((corrupt, st1), sk, augShares, coinsVec, bundles)).bind fun s =>
              ((OracleComp.interpret OracleComp.countingUniform
                (F.frostOuterProg isElem description parties threshold width machine c deg n
                  budget s)).run 0).bind fun run =>
                PMF.pure (OracleComp.validIndex qCount run.2 run.1.1).isSome := by
      simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind, frostOuterProg, hv, ↓reduceIte]
      rfl
    dsimp only [pk, vks, forgeIn, shareVals, augSet] at hsim heq_out
    rw [← heq_out]
    exact (congrFun (congrArg DFunLike.coe hsim) true).le
  · simp [frostOuterProg, hv, OracleComp.interpret_pure, OracleComp.validIndex,
      PMF.bind_apply, PMF.pure_apply]

private lemma frostOuterFork_le_succ
    (isElem : F.Desc × List Bool → Bool) (description : ℕ → F.Desc)
    (parties threshold width : ℕ → ℕ) (A : F.FROSTForger)
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg keyC keyD n : ℕ)
    (default : BitString (width n)) :
    let budget := savedCoinBudget c deg keyC keyD n
    let qCount := budget * (parties n + 1) + 1
    let d := description n
    let succNN : ℝ≥0 := (1 / F.order d : ℝ≥0) + (1 / 2 ^ width n : ℝ≥0) +
      ((threshold n - 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
      (budget : ℝ≥0) * (((2 * parties n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))
    (Forking.fork (F.frostOuterFirst description parties threshold width A n budget)
      (OracleComp.forkingAlgorithm default qCount
        (F.frostOuterProg isElem description parties threshold width machine c deg n budget))).map
        Option.isSome true ≤
      (succNN : ℝ≥0∞) +
        (F.discreteLogGame (fun m => PMF.pure (description m))
          (F.frostDiscreteLogAdversary isElem parties threshold width A machine c deg keyC keyD)
          n) true := by
  intro budget qCount d succNN
  refine (pmf_map_bool_le_add _ Option.isSome
    (Option.any fun x =>
      decide ((ofBits x.2.1.1.2.1 : ZMod (F.order d)) = (ofBits x.2.2.1.2.1 : ZMod (F.order d))))
    (Option.any fun x =>
      decide ((ofBits x.2.1.1.2.1 : ZMod (F.order d)) ≠ (ofBits x.2.2.1.2.1 : ZMod (F.order d))))
    fun r hr => ?_).trans ?_
  · cases r with
    | none => simp at hr
    | some x =>
      by_cases h :
          (ofBits x.2.1.1.2.1 : ZMod (F.order d)) = (ofBits x.2.2.1.2.1 : ZMod (F.order d))
      · left; simp [h]
      · right; simp [h]
  · have hcol := F.prob_fork_collision_mod_le
      (F.frostOuterFirst description parties threshold width A n budget)
      (F.frostOuterProg isElem description parties threshold width machine c deg n budget)
      default d (F.frostOuterProg_addr isElem description parties threshold width machine c deg n
        budget default)
    have hneq := (F.frostOuterFork_neq_le_idealDL isElem description parties threshold width A
      machine c deg keyC keyD n default).trans
      (F.frostOuterFork_idealDL_le_dlGame isElem description parties threshold width A machine
        c deg keyC keyD n)
    refine (add_le_add hcol hneq).trans_eq ?_
    simp only [succNN, ENNReal.coe_add]; ac_rfl

private lemma frostSucc_toReal_le (q : ℕ) (p t w bgt : ℕ) (dlProb : ENNReal) (n : ℕ) :
    let succNN : ℝ≥0 := (1 / q : ℝ≥0) + (1 / 2 ^ w : ℝ≥0) +
      ((t - 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
      (bgt : ℝ≥0) * (((2 * p : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))
    ((succNN : ℝ≥0∞) + dlProb).toReal ≤
      ((1 / q : ℝ≥0) : ℝ) + ((1 / 2 ^ w : ℝ≥0) : ℝ) + (t : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) +
        (bgt : ℝ) * (2 * p : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) + (dlProb.toNNReal : ℝ) := by
  intro succNN
  by_cases htop : dlProb = ⊤
  · simp only [htop, add_top, ENNReal.toReal_top]
    positivity
  · rw [ENNReal.toReal_add ENNReal.coe_ne_top htop, ENNReal.coe_toReal,
      ← ENNReal.coe_toNNReal_eq_toReal dlProb]
    have htsub : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le _ 1
    simp only [succNN, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_mul]
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
    have hsub : ((t - 1 : ℕ) : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) ≤
        (t : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) := mul_le_mul_of_nonneg_right htsub (by positivity)
    rw [← mul_assoc (bgt : ℝ)]; linarith

private theorem frostEufCmaGame_succProbability_le
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {description : ℕ → F.Desc}
    (hdesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {parties : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (threshold width : ℕ → ℕ)
    {A : F.FROSTForger} (hA : A.IsPPT)
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg : ℕ)
    (hcoins : ∀ (n : ℕ) (forgeIn : List Bool) (Store : Type)
      (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (A.forge n forgeIn) s =
        (BitString.uniformList
          (c * ((encProd encUnary encBits (n, forgeIn)).length + 1) ^ deg)).bind fun coins =>
            ProbOracleComp.runWith oracle
              ((Decoder.bits.pair Decoder.bits).decode <$>
                machine.runCoins
                  (fun op word => ProbOracleComp.query (spec := fun _ => List Bool) (op, word))
                  coins (encProd encUnary encBits (n, forgeIn))) s) :
    ∃ keyC keyD : ℕ, ∀ (n : ℕ),
      1 ≤ threshold n → threshold n ≤ parties n → parties n < F.order (description n) →
      let budget := savedCoinBudget c deg keyC keyD n
      let qCount := budget * (parties n + 1) + 1
      let d := description n
      (Game.succProbability (F.frostEufCmaGame isElem description parties threshold width A n) :
          ℝ) ≤
        qCount * ((1 / 2 ^ width n : ℝ≥0) : ℝ) +
          √(qCount * (((1 / F.order d : ℝ≥0) : ℝ) + ((1 / 2 ^ width n : ℝ≥0) : ℝ) +
            (threshold n : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) +
            budget * (2 * parties n : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) +
            (Game.succProbability (F.discreteLogGame (fun m => PMF.pure (description m))
              (F.frostDiscreteLogAdversary isElem parties threshold width A machine c deg
                keyC keyD) n) : ℝ))) +
          ((threshold n : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) +
            budget * (2 * parties n : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) +
            ((2 * budget ^ 2 * (parties n + 1) : ℕ) : ℝ) *
              ((1 / F.order d : ℝ≥0) : ℝ)) := by
  obtain ⟨keyC, keyD, hbody⟩ :=
    F.frostEufCmaGame_body_closeTo_equiv hmem hdesc hparties threshold width hA machine c deg hcoins
  refine ⟨keyC, keyD, fun n ht1 htp hpq => ?_⟩
  obtain ⟨hbudget, hgame⟩ := hbody n ht1 htp hpq
  let budget := savedCoinBudget c deg keyC keyD n
  let qCount := budget * (parties n + 1) + 1
  let d := description n
  let default : BitString (width n) := fun _ => false
  have hord : (F.order d : ℝ≥0) ≠ 0 := by exact_mod_cast (F.prime_order d).ne_zero
  let epsNN : ℝ≥0 := (threshold n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
    (budget : ℝ≥0) * (((2 * parties n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
    ((2 * budget ^ 2 * (parties n + 1) : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0)
  have heps_eq : (epsNN : ℝ≥0∞) = ↑(threshold n : ℝ≥0) / 2 ^ n +
      ((budget : ℝ≥0∞) * (((2 * parties n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) +
        ((2 * budget ^ 2 * (parties n + 1) : ℕ) : ℝ≥0∞) / F.order d) := by
    simp only [epsNN, div_eq_mul_inv, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast]
    rw [ENNReal.coe_inv (by positivity : (2 ^ n : ℝ≥0) ≠ 0), ENNReal.coe_inv hord]; push_cast; ring
  have hacc : (F.frostEufCmaGame isElem description parties threshold width A n) true ≤
      _ + (epsNN : ℝ≥0∞) :=
    heps_eq ▸ hgame.trans (add_le_add (F.frostEufCmaGame_acc_le_counting isElem description parties
      threshold width A machine c deg keyC keyD n hbudget) le_rfl)
  have hfork := F.frostOuterFork_le_succ isElem description parties threshold width A machine
    c deg keyC keyD n default
  have hreal := OracleComp.toReal_le_add_sqrt_fork_of_le
    (F.frostOuterFirst description parties threshold width A n budget)
    (F.frostOuterProg isElem description parties threshold width machine c deg n budget)
    default (F.frostOuterProg_isQueryBounded isElem description parties threshold width machine
      c deg n budget) ENNReal.coe_ne_top hacc hfork
    (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, PMF.apply_ne_top _ _⟩)
  have hsuccProb : (Game.succProbability (F.frostEufCmaGame isElem description parties threshold
      width A n) : ℝ) =
      ((F.frostEufCmaGame isElem description parties threshold width A n) true).toReal :=
    ENNReal.coe_toNNReal_eq_toReal _
  have hsucc_toReal := frostSucc_toReal_le (F.order d) (parties n) (threshold n) (width n) budget
    ((F.discreteLogGame (fun m => PMF.pure (description m))
      (F.frostDiscreteLogAdversary isElem parties threshold width A machine c deg keyC keyD) n)
      true) n
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsucc_toReal (Nat.cast_nonneg qCount))
  have heps_toReal : (epsNN : ℝ≥0∞).toReal = (threshold n : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) +
      (budget : ℝ) * (2 * parties n : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) +
      ((2 * budget ^ 2 * (parties n + 1) : ℕ) : ℝ) * ((1 / F.order d : ℝ≥0) : ℝ) := by
    rw [ENNReal.coe_toReal]; simp [epsNN, div_eq_mul_inv]; ring
  have hqdiv : (qCount : ℝ) / (Fintype.card (BitString (width n)) : ℝ) =
      (qCount : ℝ) * ((1 / 2 ^ width n : ℝ≥0) : ℝ) := by
    simp [div_eq_mul_inv]
  rw [hsuccProb]; exact hreal.trans (by linarith)

variable {F} in
/-- **Word-level FROST satisfies static-corruption EUF-CMA security in the random-oracle model
under the discrete-logarithm assumption** (Komlo and Goldberg, SAC 2020). Fix a group family
`description`, an efficient group-element membership predicate `isElem`, and computable party count
`parties`, threshold `threshold`, and random-oracle challenge width `width` satisfying
`1 ≤ threshold n ≤ parties n < F.order (description n)` eventually, with negligible
`1 / F.order (description n)` and negligible `1 / 2 ^ width n`. If discrete logarithms are hard
for `fun n => PMF.pure (description n)`, then word-level FROST is EUF-CMA secure. -/
public theorem DiscreteLog.frost_eufCma
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {parties threshold width : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (ht1 : ∀ᶠ n in Filter.atTop, 1 ≤ threshold n)
    (htp : ∀ᶠ n in Filter.atTop, threshold n ≤ parties n)
    (hpq : ∀ᶠ n in Filter.atTop, parties n < F.order (description n))
    (horder : Negligible fun n => (1 / F.order (description n) : ℝ≥0))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    F.FROSTSecure isElem description parties threshold width := by
  intro A hA
  obtain ⟨k, Control, _, machine, c, deg, hmachine, hcoins⟩ :=
    F.runWith_forge_eq_runCoins hA
  obtain ⟨keyC, keyD, hle⟩ :=
    F.frostEufCmaGame_succProbability_le hmem hdesc hparties threshold width hA machine c deg hcoins
  have hDLadv := hDL _ (F.isPPTOn_frostDiscreteLogAdversary hisElem hmem hparties hthresh hwidth
    hA machine c deg keyC keyD hmachine)
  have hbound : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (F.frostEufCmaGame isElem description parties threshold width A n) :
        ℝ) ≤
      ((savedCoinBudget c deg keyC keyD n * (parties n + 1) + 1 : ℕ) : ℝ) *
          ((1 / 2 ^ width n : ℝ≥0) : ℝ) +
        √(((savedCoinBudget c deg keyC keyD n * (parties n + 1) + 1 : ℕ) : ℝ) *
          (((1 / F.order (description n) : ℝ≥0) : ℝ) + ((1 / 2 ^ width n : ℝ≥0) : ℝ) +
            (threshold n : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) +
            (savedCoinBudget c deg keyC keyD n : ℝ) * (2 * parties n : ℝ) *
              ((1 / 2 ^ n : ℝ≥0) : ℝ) +
            (Game.succProbability (F.discreteLogGame (fun m => PMF.pure (description m))
              (F.frostDiscreteLogAdversary isElem parties threshold width A machine c deg
                keyC keyD) n) : ℝ))) +
        ((threshold n : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) +
          (savedCoinBudget c deg keyC keyD n : ℝ) * (2 * parties n : ℝ) *
            ((1 / 2 ^ n : ℝ≥0) : ℝ) +
          ((2 * savedCoinBudget c deg keyC keyD n ^ 2 * (parties n + 1) : ℕ) : ℝ) *
            ((1 / F.order (description n) : ℝ≥0) : ℝ)) := by
    filter_upwards [ht1, htp, hpq] with n hn1 hnp hnq
    exact hle n hn1 hnp hnq
  have hbudget := polynomiallyBounded_savedCoinBudget c deg keyC keyD
  negligible eventually hbound

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Turing.MultiTapeTM
open scoped NNReal

/-- Specialization of `PrimeOrderGroupFamily.DiscreteLog.frost_eufCma` to a
`DecodablePrimeOrderGroupFamily`, using its canonical polynomial-time membership predicate
`F.isElem`. -/
public theorem DiscreteLog.frost_eufCma {F : DecodablePrimeOrderGroupFamily}
    {description : ℕ → F.Desc}
    (hDL : F.toPrimeOrderGroupFamily.DiscreteLog fun n => PMF.pure (description n))
    (hdesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {parties threshold width : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (ht1 : ∀ᶠ n in Filter.atTop, 1 ≤ threshold n)
    (htp : ∀ᶠ n in Filter.atTop, threshold n ≤ parties n)
    (hpq : ∀ᶠ n in Filter.atTop, parties n < F.order (description n))
    (horder : Negligible fun n => (1 / F.order (description n) : ℝ≥0))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    F.toPrimeOrderGroupFamily.FROSTSecure F.isElem description parties threshold width :=
  PrimeOrderGroupFamily.DiscreteLog.frost_eufCma
    F.computableInPolyTime_isElem F.isElem_eq_true_iff
    hDL hdesc hparties hthresh hwidth ht1 htp hpq horder hchallenge

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
