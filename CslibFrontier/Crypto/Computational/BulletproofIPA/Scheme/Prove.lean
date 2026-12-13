/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Verify
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Bulletproofs IPA: Recursive `k`-Round Prover and Completeness

Word-level realization of the `k`-round recursive inner-product argument prover `ipaProve` from
`CslibFrontier/Crypto/Protocols/BulletproofIPA.lean` over any `F : PrimeOrderGroupFamily`,
together with polynomial-time certification and word-level completeness against `ipaVerifyWord`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.ipaProveWord`: scalar-matrix word-level prover producing an
  `IPAProofWord` matching `Protocols.BulletproofIPA.ipaProve`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_ipaProveWord_on`: uniform
  `ComputableInPolyTime` certificate for `ipaProveWord` on valid generator encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaProveWord_toWord`: exact faithfulness of `ipaProveWord`
  to `Protocols.BulletproofIPA.ipaProve` on canonical word encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaVerifyWord_ipaProveWord_eq_true`: exact completeness of
  `ipaProveWord` against `ipaVerifyWord` for arbitrary recursion depth `k`.

## Implementation notes

* To avoid repeated group-element re-encoding inside the recursive fold, `ipaProveWord` tracks
  the folded generators `(gRows, hRows)` as explicit `ZMod q` linear combinations of the initial
  generators (initialized to `eyeMod q n`), computes pure-scalar round instructions
  `IPAScalarRound` inside the challenge fold, and evaluates each round's `(L, R)` commitment pair
  once at the end via `ipaEvalScalarRound`.
* Polynomial encoding-length bounds for `ComputableInPolyTime.foldlWith` are tracked cleanly by
  two `Prop`-valued invariant structures, `IPAScalarRoundBounded` and `IPAProveStateBounded`.
* `IPAProveFoldMatches` bundles the three inductive postconditions of `ipaProveWord_fold_aux`
  (round list, `finalA`, `finalB`) as named fields rather than positional conjunction projections.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM Protocols.BulletproofIPA
open scoped BigOperators

/-! ## Scalar prover definitions and polynomial-time certification -/

variable (F : PrimeOrderGroupFamily)

/-- Scalar round instructions expressing each round's cross-terms directly in terms of the initial
generators `(gens.g, gens.h, gens.u)`. -/
@[ext] private structure IPAScalarRound where
  /-- Generator-`g` scalars for `L`. -/
  gL : List ℕ
  /-- Generator-`h` scalars for `L`. -/
  hL : List ℕ
  /-- Generator-`u` scalar for `L`. -/
  zL : ℕ
  /-- Generator-`g` scalars for `R`. -/
  gR : List ℕ
  /-- Generator-`h` scalars for `R`. -/
  hR : List ℕ
  /-- Generator-`u` scalar for `R`. -/
  zR : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `IPAScalarRound`. -/
private enc_structure encIPAScalarRound : IPAScalarRound where
  gL : (encList encNat),
  hL : (encList encNat),
  zL : encNat,
  gR : (encList encNat),
  hR : (encList encNat),
  zR : encNat

/-- Pure-scalar intermediate prover state inside the challenge fold. -/
@[ext] private structure IPAProveState where
  /-- Current linear combinations for folded `g` generators over initial `gens.g`. -/
  gRows : List (List ℕ)
  /-- Current linear combinations for folded `h` generators over initial `gens.h`. -/
  hRows : List (List ℕ)
  /-- Current reduced witness `(a, b)`. -/
  w : IPAWitnessWord
  /-- Accumulated scalar round cross-terms in reverse order. -/
  rounds : List IPAScalarRound
  deriving DecidableEq

/-- Bit-string encoding of `IPAProveState`. -/
private enc_structure encIPAProveState : IPAProveState where
  gRows : (encList (encList encNat)),
  hRows : (encList (encList encNat)),
  w : encIPAWitnessWord,
  rounds : (encList encIPAScalarRound)

/-- Scalar `n × n` identity matrix modulo `q` used to track generator weights in `ipaProveWord`. -/
private def eyeMod (q n : ℕ) : List (List ℕ) :=
  (List.range n).map fun i => (List.range n).map fun j => if decide (i = j) then 1 % q else 0

/-- Single accumulator step for `combineRows` modulo `q`. -/
private def combineRowsStep (q : ℕ) (acc : List ℕ) (p : ℕ × List ℕ) : List ℕ :=
  (acc.zip p.2).map fun u => (u.1 + p.1 * u.2) % q

/-- Scalar linear combination `∑ cs[i] • rows[i] mod q` of length-`n` coefficient rows. -/
private def combineRows (q n : ℕ) (cs : List ℕ) (rows : List (List ℕ)) : List ℕ :=
  (cs.zip rows).foldl (combineRowsStep q) (List.replicate n 0)

/-- Fold rows in halves with coefficients `(aCoeff, bCoeff)` modulo `q`. -/
private def foldRows (q aCoeff bCoeff : ℕ) (rows : List (List ℕ)) : List (List ℕ) :=
  let m := rows.length / 2
  ((rows.take m).zip (rows.drop m)).map fun p =>
    (p.1.zip p.2).map fun u => (u.1 * aCoeff + u.2 * bCoeff) % q

/-- Compute the scalar cross-term instruction `(L, R)` for the current folded rows and witness. -/
private def ipaScalarRoundOf (q n : ℕ) (gRows hRows : List (List ℕ))
    (w : IPAWitnessWord) : IPAScalarRound :=
  let m := w.a.length / 2
  let aL := w.a.take m
  let aR := w.a.drop m
  let bL := w.b.take m
  let bR := w.b.drop m
  let gLRows := gRows.take m
  let gRRows := gRows.drop m
  let hLRows := hRows.take m
  let hRRows := hRows.drop m
  { gL := combineRows q n aL gRRows
    hL := combineRows q n bR hLRows
    zL := dotProductNat q aL bR
    gR := combineRows q n aR gLRows
    hR := combineRows q n bL hRRows
    zR := dotProductNat q aR bL }

/-- Evaluate a scalar round instruction `sr` into encoded group commitments `(L, R)`. -/
private def ipaEvalScalarRound (d : F.Desc) (gens : IPAGensWord)
    (sr : IPAScalarRound) : IPARoundWord :=
  let cL := F.add (d, F.add (d, F.groupMsmWord d sr.gL gens.g, F.groupMsmWord d sr.hL gens.h),
    F.smul (d, sr.zL, gens.u))
  let cR := F.add (d, F.add (d, F.groupMsmWord d sr.gR gens.g, F.groupMsmWord d sr.hR gens.h),
    F.smul (d, sr.zR, gens.u))
  ⟨cL, cR⟩

/-- Single scalar-multiplier halving step of `ipaProveWord` on challenge `x`. -/
private def ipaProveWordStep (q n : ℕ) (st : IPAProveState) (x : ℕ) : IPAProveState :=
  let sr := ipaScalarRoundOf q n st.gRows st.hRows st.w
  let xm := x % q
  let xi := invModNat q x
  { gRows := foldRows q xi xm st.gRows
    hRows := foldRows q xm xi st.hRows
    w := ipaFoldWitnessWord q st.w x
    rounds := sr :: st.rounds }

/-- Well-formedness check on input vector lengths and challenge count for `ipaProveWord`. -/
private def ipaProveOkLen (gens : IPAGensWord) (w : IPAWitnessWord) (xs : List ℕ) : Bool :=
  decide (0 < gens.g.length) && decide (gens.g.length = gens.h.length) &&
  decide (w.a.length = gens.g.length) && decide (w.b.length = gens.g.length) &&
  decide (PrimeOrderGroupFamily.pow2Capped gens.g.length xs = gens.g.length)

/-- Initial matrix-multiplier accumulator state for `ipaProveWord`. -/
private def ipaProveInitState (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) :
    IPAProveState :=
  { gRows := eyeMod (F.order d) gens.g.length
    hRows := eyeMod (F.order d) gens.g.length
    w := ⟨w.a.map (· % F.order d), w.b.map (· % F.order d)⟩
    rounds := [] }

/-- Word-level `k`-round IPA prover matching `ipaProve` on canonical word encodings. -/
def ipaProveWord (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord)
    (xs : List ℕ) : IPAProofWord :=
  let q := F.order d
  let n := gens.g.length
  let xsSafe := if ipaProveOkLen gens w xs then xs else []
  let st := xsSafe.foldl (ipaProveWordStep q n) (F.ipaProveInitState d gens w)
  let rnds := st.rounds.reverse.map (F.ipaEvalScalarRound d gens)
  ⟨rnds, st.w.a.headD 0, st.w.b.headD 0⟩

/-- Length and modulus bounds on every component of an `IPAScalarRound`. -/
private structure IPAScalarRoundBounded (q n : ℕ) (sr : IPAScalarRound) : Prop where
  gL_length : sr.gL.length ≤ n
  hL_length : sr.hL.length ≤ n
  gR_length : sr.gR.length ≤ n
  hR_length : sr.hR.length ≤ n
  gL_lt : ∀ v ∈ sr.gL, v < q
  hL_lt : ∀ v ∈ sr.hL, v < q
  zL_lt : sr.zL < q
  gR_lt : ∀ v ∈ sr.gR, v < q
  hR_lt : ∀ v ∈ sr.hR, v < q
  zR_lt : sr.zR < q

/-- Length and modulus invariants preserved across every step of `ipaProveWordStep`. -/
private structure IPAProveStateBounded (q n nw : ℕ) (st : IPAProveState) : Prop where
  gLen : st.gRows.length ≤ n
  gRows : ∀ r ∈ st.gRows, r.length ≤ n ∧ ∀ v ∈ r, v < q
  hLen : st.hRows.length ≤ n
  hRows : ∀ r ∈ st.hRows, r.length ≤ n ∧ ∀ v ∈ r, v < q
  wBounded : st.w.IsBounded q nw
  rnds : ∀ sr ∈ st.rounds, IPAScalarRoundBounded q n sr

private theorem eyeMod_spec {q n : ℕ} (hq : 0 < q) :
    (eyeMod q n).length = n ∧ ∀ r ∈ eyeMod q n, r.length = n ∧ ∀ v ∈ r, v < q := by
  refine ⟨by simp [eyeMod], ?_⟩
  intro r hr
  simp only [eyeMod, List.mem_map, List.mem_range] at hr
  obtain ⟨i, _, rfl⟩ := hr
  refine ⟨by simp, fun v hv => ?_⟩
  simp only [List.mem_map, List.mem_range] at hv
  obtain ⟨j, _, rfl⟩ := hv
  split_ifs
  · exact Nat.mod_lt _ hq
  · exact hq

private theorem combineRowsStep_spec {q n : ℕ} (hq : 0 < q) {acc r : List ℕ} {c : ℕ}
    (hacc : acc.length ≤ n) :
    (combineRowsStep q acc (c, r)).length ≤ n ∧
      ∀ v ∈ combineRowsStep q acc (c, r), v < q := by
  refine ⟨?_, ?_⟩
  · simp only [combineRowsStep, List.length_map, List.length_zip]
    omega
  · intro v hv
    simp only [combineRowsStep, List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv
    exact Nat.mod_lt _ hq

private theorem combineRows_foldl_spec {q n : ℕ} (hq : 0 < q) (l : List (ℕ × List ℕ))
    (acc : List ℕ) (hl : acc.length ≤ n) (hv : ∀ v ∈ acc, v < q) :
    (l.foldl (combineRowsStep q) acc).length ≤ n ∧
      ∀ v ∈ l.foldl (combineRowsStep q) acc, v < q := by
  induction l generalizing acc with
  | nil => exact ⟨hl, hv⟩
  | cons p l ih =>
    obtain ⟨hl', hv'⟩ := combineRowsStep_spec hq hl (r := p.2) (c := p.1)
    exact ih _ hl' hv'

private theorem combineRows_spec {q n : ℕ} (hq : 0 < q) (cs : List ℕ) (rows : List (List ℕ)) :
    (combineRows q n cs rows).length ≤ n ∧ ∀ v ∈ combineRows q n cs rows, v < q := by
  refine combineRows_foldl_spec hq (cs.zip rows) (List.replicate n 0) (by simp) fun v hv => ?_
  rcases List.mem_replicate.mp hv with ⟨_, rfl⟩
  exact hq

private theorem foldRows_spec {q n : ℕ} (a b : ℕ) (hq : 0 < q) {rows : List (List ℕ)}
    (hr : rows.length ≤ n) (helems : ∀ r ∈ rows, r.length ≤ n) :
    (foldRows q a b rows).length ≤ n ∧
      ∀ r ∈ foldRows q a b rows, r.length ≤ n ∧ ∀ v ∈ r, v < q := by
  refine ⟨?_, ?_⟩
  · simp only [foldRows, List.length_map, List.length_zip, List.length_take]
    omega
  · intro r' hr'
    simp only [foldRows, List.mem_map] at hr'
    obtain ⟨p, hp, rfl⟩ := hr'
    have hp1 : p.1 ∈ rows := List.mem_of_mem_take (List.of_mem_zip hp).1
    have hlen1 := helems p.1 hp1
    refine ⟨?_, ?_⟩
    · simp only [List.length_map, List.length_zip]
      omega
    · intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      exact Nat.mod_lt _ hq

private theorem computableInPolyTime_eyeMod {α : Type} {enc : α ↪ List Bool}
    {q n : α → ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => eyeMod (q a) (n a)) enc (encList (encList encNat)) := by
  realize_ppt [eyeMod]

@[fun_prop]
private theorem computableInPolyTime_combineRows {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {n : α → ℕ} {cs : α → List ℕ} {rows : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hn : ComputableInPolyTime n enc encUnary)
    (hcs : ComputableInPolyTime cs enc (encList encNat))
    (hrows : ComputableInPolyTime rows enc (encList (encList encNat))) :
    ComputableInPolyTime (fun a => combineRows (F.order (d a)) (n a) (cs a) (rows a))
      enc (encList encNat) := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  have hstep : ComputableInPolyTime
      (fun ⟨⟨d, acc⟩, p⟩ => combineRowsStep (F.order d) acc p)
      (encProd (encProd F.encDesc (encList encNat)) (encProd encNat (encList encNat)))
      (encList encNat) := by
    realize_ppt [combineRowsStep]
  have hql : PolyBounded (fun a => (enc a).length) (fun a => (F.order (d a)).bits.length) := by
    simpa only [encNat_apply] using hq.polyBounded_length
  let B := fun a => n a * (2 * (encNat (F.order (d a))).length + 1)
  have hB : PolyBounded (fun a => (enc a).length) B := by
    dsimp [B]
    growth_poly [hql]
  have hinit : ComputableInPolyTime (fun a => List.replicate (n a) 0) enc (encList encNat) := by
    realize_ppt
  have hzip : ComputableInPolyTime (fun a => (cs a).zip (rows a))
      enc (encList (encProd encNat (encList encNat))) := by realize_ppt
  refine (ComputableInPolyTime.foldlWith (encA := encProd encNat (encList encNat))
    (encB := encList encNat) (encP := F.encDesc)
    (step := fun d acc p => combineRowsStep (F.order d) acc p)
    hd hzip hinit hstep hB ?_).of_enc_eq fun _ => rfl
  intro a i _
  obtain ⟨hl, hv⟩ := combineRows_foldl_spec (n := n a) (F.prime_order (d a)).pos
    (((cs a).zip (rows a)).take i) (List.replicate (n a) 0) (by simp) fun v hv => by
      rcases List.mem_replicate.mp hv with ⟨_, rfl⟩
      exact (F.prime_order (d a)).pos
  exact length_encList_le_mul encNat hl fun v hvm => length_encNat_mono (hv v hvm).le

@[fun_prop]
private theorem computableInPolyTime_foldRows {α : Type} {enc : α ↪ List Bool}
    {q aCoeff bCoeff : α → ℕ} {rows : α → List (List ℕ)}
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime aCoeff enc encNat)
    (hb : ComputableInPolyTime bCoeff enc encNat)
    (hrows : ComputableInPolyTime rows enc (encList (encList encNat))) :
    ComputableInPolyTime (fun a => foldRows (q a) (aCoeff a) (bCoeff a) (rows a))
      enc (encList (encList encNat)) := by
  have hm : ComputableInPolyTime (fun a => (rows a).length / 2) enc encUnary := by realize_ppt
  have hpairs : ComputableInPolyTime
      (fun a => ((rows a).take ((rows a).length / 2)).zip
        ((rows a).drop ((rows a).length / 2)))
      enc (encList (encProd (encList encNat) (encList encNat))) := by realize_ppt
  realize_ppt [foldRows]

private theorem computableInPolyTime_ipaProveWordStep :
    ComputableInPolyTime
      (fun ⟨⟨⟨d, n⟩, st⟩, x⟩ => ipaProveWordStep (F.order d) n st x)
      (encProd (encProd (encProd F.encDesc encUnary) encIPAProveState) encNat)
      encIPAProveState := by
  have hm : ComputableInPolyTime
      (fun ⟨⟨⟨_, _⟩, st⟩, _⟩ => st.w.a.length / 2)
      (encProd (encProd (encProd F.encDesc encUnary) encIPAProveState) encNat) encUnary := by
    realize_ppt
  realize_ppt [ipaProveWordStep, ipaScalarRoundOf]

private theorem length_encList_nat_bound {l : List ℕ} {m q : ℕ}
    (hl : l.length ≤ m) (hv : ∀ v ∈ l, v < q) :
    (encList encNat l).length ≤ m * (2 * (encNat q).length + 1) :=
  length_encList_le_mul encNat hl fun v hvm => length_encNat_mono (hv v hvm).le

private theorem ipaProveWordStep_bounded {q n nw : ℕ} (hq : 0 < q) (st : IPAProveState) (x : ℕ)
    (hst : IPAProveStateBounded q n nw st) :
    IPAProveStateBounded q n nw (ipaProveWordStep q n st x) := by
  have hg' := foldRows_spec (invModNat q x) (x % q) hq hst.gLen fun r hrm => (hst.gRows r hrm).1
  have hh' := foldRows_spec (x % q) (invModNat q x) hq hst.hLen fun r hrm => (hst.hRows r hrm).1
  have hw' := ipaFoldWitnessWord_isBounded hq st.w x hst.wBounded.a_length hst.wBounded.b_length
  have c1 := combineRows_spec (n := n) hq (st.w.a.take (st.w.a.length / 2))
    (st.gRows.drop (st.w.a.length / 2))
  have c2 := combineRows_spec (n := n) hq (st.w.b.drop (st.w.a.length / 2))
    (st.hRows.take (st.w.a.length / 2))
  have c3 := combineRows_spec (n := n) hq (st.w.a.drop (st.w.a.length / 2))
    (st.gRows.take (st.w.a.length / 2))
  have c4 := combineRows_spec (n := n) hq (st.w.b.take (st.w.a.length / 2))
    (st.hRows.drop (st.w.a.length / 2))
  have hdot {l₁ l₂ : List ℕ} : dotProductNat q l₁ l₂ < q := dotProductNat_lt hq l₁ l₂
  refine ⟨hg'.1, hg'.2, hh'.1, hh'.2, hw', ?_⟩
  intro sr hsr
  simp only [ipaProveWordStep, List.mem_cons] at hsr
  rcases hsr with rfl | hsr
  · exact ⟨c1.1, c2.1, c3.1, c4.1, c1.2, c2.2, hdot, c3.2, c4.2, hdot⟩
  · exact hst.rnds sr hsr

private theorem ipaProveWord_foldl_bounded {q n nw : ℕ} (hq : 0 < q) (l : List ℕ)
    (st : IPAProveState) (hst : IPAProveStateBounded q n nw st) :
    IPAProveStateBounded q n nw (l.foldl (ipaProveWordStep q n) st) ∧
      (l.foldl (ipaProveWordStep q n) st).rounds.length = st.rounds.length + l.length := by
  induction l generalizing st with
  | nil => exact ⟨hst, by simp⟩
  | cons x l ih =>
    obtain ⟨hb, hl⟩ := ih (ipaProveWordStep q n st x) (ipaProveWordStep_bounded hq st x hst)
    refine ⟨hb, ?_⟩
    rw [List.foldl_cons, hl]
    dsimp [ipaProveWordStep]
    omega

private theorem length_encIPAScalarRound_le {sr : IPAScalarRound} {n q : ℕ}
    (hsr : IPAScalarRoundBounded q n sr) :
    (encIPAScalarRound sr).length ≤
      16 * (n * (2 * (encNat q).length + 1) + (encNat q).length + 4) := by
  have h1 := length_encList_nat_bound hsr.gL_length hsr.gL_lt
  have h2 := length_encList_nat_bound hsr.hL_length hsr.hL_lt
  have h3 := length_encList_nat_bound hsr.gR_length hsr.gR_lt
  have h4 := length_encList_nat_bound hsr.hR_length hsr.hR_lt
  have hzL := length_encNat_mono hsr.zL_lt.le
  have hzR := length_encNat_mono hsr.zR_lt.le
  enc_len [encIPAScalarRound_apply]

private def ipaProveStateBound (bq n nw rLen : ℕ) : ℕ :=
  16 * (n * (2 * (n * (2 * bq + 1)) + 1) + nw * (2 * bq + 1) +
    rLen * (2 * (16 * (n * (2 * bq + 1) + bq + 4)) + 1) + 16)

private theorem length_encIPAProveState_le {q n nw rLen : ℕ} {st : IPAProveState}
    (hst : IPAProveStateBounded q n nw st) (hr : st.rounds.length ≤ rLen) :
    (encIPAProveState st).length ≤ ipaProveStateBound (encNat q).length n nw rLen := by
  have hgr := length_encList_le_mul (encList encNat) hst.gLen fun r hrm =>
    length_encList_nat_bound (hst.gRows r hrm).1 (hst.gRows r hrm).2
  have hhr := length_encList_le_mul (encList encNat) hst.hLen fun r hrm =>
    length_encList_nat_bound (hst.hRows r hrm).1 (hst.hRows r hrm).2
  have hwa := length_encList_nat_bound hst.wBounded.a_length hst.wBounded.a_lt
  have hwb := length_encList_nat_bound hst.wBounded.b_length hst.wBounded.b_lt
  have hrnds := length_encList_le_mul encIPAScalarRound hr fun sr hsrm =>
    length_encIPAScalarRound_le (hst.rnds sr hsrm)
  unfold ipaProveStateBound
  enc_len [encIPAProveState_apply, encIPAWitnessWord_apply]

private theorem ipaProveWord_init_bounded {q n : ℕ} (hq : 0 < q) (wa wb : List ℕ) :
    IPAProveStateBounded q n (wa.length + wb.length)
      { gRows := eyeMod q n
        hRows := eyeMod q n
        w := ⟨wa.map (· % q), wb.map (· % q)⟩
        rounds := [] } := by
  obtain ⟨hel, hev⟩ := eyeMod_spec (n := n) hq
  have hmod {l : List ℕ} : ∀ v ∈ l.map (· % q), v < q := by
    rintro _ hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact Nat.mod_lt _ hq
  exact ⟨hel.le, fun r hr => ⟨(hev r hr).1.le, (hev r hr).2⟩,
    hel.le, fun r hr => ⟨(hev r hr).1.le, (hev r hr).2⟩,
    ⟨by simp, by simp, hmod, hmod⟩, by simp⟩

private theorem computableInPolyTime_ipaProveOkLen {α : Type} {enc : α ↪ List Bool}
    {gens : α → IPAGensWord} {w : α → IPAWitnessWord} {xs : α → List ℕ}
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => ipaProveOkLen (gens a) (w a) (xs a)) enc encBool := by
  realize_ppt [ipaProveOkLen]

private theorem polyBounded_ipaProveStateBound {α : Type} {f : α → ℕ}
    {bq n nw rLen : α → ℕ} (hbq : PolyBounded f bq) (hn : PolyBounded f n)
    (hnw : PolyBounded f nw) (hr : PolyBounded f rLen) :
    PolyBounded f (fun a => ipaProveStateBound (bq a) (n a) (nw a) (rLen a)) := by
  unfold ipaProveStateBound
  growth_poly

private theorem ipaProveWord_prefix_bound (d : F.Desc) (gens : IPAGensWord)
    (w : IPAWitnessWord) (xs : List ℕ) (i : ℕ) :
    (encIPAProveState (((if ipaProveOkLen gens w xs then xs else []).take i).foldl
        (ipaProveWordStep (F.order d) gens.g.length)
        (F.ipaProveInitState d gens w))).length ≤
      ipaProveStateBound (encNat (F.order d)).length gens.g.length (w.a.length + w.b.length)
        xs.length := by
  obtain ⟨hb, hl⟩ := ipaProveWord_foldl_bounded (F.prime_order d).pos
    ((if ipaProveOkLen gens w xs then xs else []).take i)
    (F.ipaProveInitState d gens w)
    (ipaProveWord_init_bounded (F.prime_order d).pos w.a w.b)
  have hinitRounds : (F.ipaProveInitState d gens w).rounds.length = 0 := rfl
  have hrLen : (((if ipaProveOkLen gens w xs then xs else []).take i).foldl
      (ipaProveWordStep (F.order d) gens.g.length)
      (F.ipaProveInitState d gens w)).rounds.length ≤ xs.length := by
    rw [hl, hinitRounds, zero_add, List.length_take]
    split_ifs <;> simp
  exact length_encIPAProveState_le hb hrLen

private theorem computableInPolyTime_ipaProveWord_fold {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord} {xs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => (if ipaProveOkLen (gens a) (w a) (xs a) then xs a else []).foldl
        (ipaProveWordStep (F.order (d a)) (gens a).g.length)
        (F.ipaProveInitState (d a) (gens a) (w a)))
      enc encIPAProveState := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  have _ := computableInPolyTime_ipaProveOkLen hgens hw hxs
  have _ := computableInPolyTime_eyeMod hq (by realize_ppt : ComputableInPolyTime
    (fun a => (gens a).g.length) enc encUnary)
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
    (encB := encIPAProveState) (encP := encProd F.encDesc encUnary)
    (par := fun a => (d a, (gens a).g.length))
    (list := fun a => if ipaProveOkLen (gens a) (w a) (xs a) then xs a else [])
    (init := fun a => F.ipaProveInitState (d a) (gens a) (w a))
    (step := fun p st x => ipaProveWordStep (F.order p.1) p.2 st x)
    (by realize_ppt) (by realize_ppt) (by realize_ppt [ipaProveInitState])
    F.computableInPolyTime_ipaProveWordStep
    (polyBounded_ipaProveStateBound hq.polyBounded_length (by growth_poly) (by growth_poly)
      (by growth_poly))
    fun a i _ => F.ipaProveWord_prefix_bound (d a) (gens a) (w a) (xs a) i

/-- `ipaProveWord` is uniformly computable in polynomial time on valid generator encodings. -/
theorem computableInPolyTime_ipaProveWord_on {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord} {xs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hvalid : ∀ a, (gens a).IsValid F (d a)) :
    ComputableInPolyTime (fun a => F.ipaProveWord (d a) (gens a) (w a) (xs a))
      enc encIPAProofWord := by
  have _ := F.computableInPolyTime_ipaProveWord_fold hd hgens hw hxs
  -- Certify evaluating one scalar round instruction against the valid initial generators.
  have hmapStep : ComputableInPolyTime
      (fun p : α × IPAScalarRound => F.ipaEvalScalarRound (d p.1) (gens p.1) p.2)
      (encProd enc encIPAScalarRound) encIPARoundWord := by
    have hmsm (s : IPAScalarRound → List ℕ)
        (hs : ComputableInPolyTime (fun p : α × IPAScalarRound => s p.2)
          (encProd enc encIPAScalarRound) (encList encNat))
        (es : IPAGensWord → List (List Bool))
        (hes : ComputableInPolyTime (fun p : α × IPAScalarRound => es (gens p.1))
          (encProd enc encIPAScalarRound) (encList encBits))
        (hv : ∀ p : α × IPAScalarRound, ∀ e ∈ es (gens p.1), e ∈ Set.range (F.encode (d p.1))) :=
      F.computableInPolyTime_groupMsmWord_on (by realize_ppt : ComputableInPolyTime
        (fun p : α × IPAScalarRound => d p.1) (encProd enc encIPAScalarRound) F.encDesc) hs hes hv
    have _ := hmsm IPAScalarRound.gL (by realize_ppt) IPAGensWord.g (by realize_ppt)
      fun p => (hvalid p.1).g_mem_range
    have _ := hmsm IPAScalarRound.hL (by realize_ppt) IPAGensWord.h (by realize_ppt)
      fun p => (hvalid p.1).h_mem_range
    have _ := hmsm IPAScalarRound.gR (by realize_ppt) IPAGensWord.g (by realize_ppt)
      fun p => (hvalid p.1).g_mem_range
    have _ := hmsm IPAScalarRound.hR (by realize_ppt) IPAGensWord.h (by realize_ppt)
      fun p => (hvalid p.1).h_mem_range
    realize_ppt [ipaEvalScalarRound]
  realize_ppt [ipaProveWord]

/-! ## Prover correctness and completeness -/

private theorem combineRowsStep_ofFn (q n : ℕ) [NeZero q] (acc r : Fin n → ZMod q)
    (c : ZMod q) :
    combineRowsStep q (List.ofFn fun j => (acc j).val)
        (c.val, List.ofFn fun j => (r j).val) =
      List.ofFn fun j => (acc j + c * r j).val := by
  apply List.ext_getElem
  · simp [combineRowsStep, List.length_map, List.length_zip]
  · intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp only [combineRowsStep, List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    have hlt : ((acc ⟨i, hi₂⟩).val + c.val * (r ⟨i, hi₂⟩).val) % q < q :=
      Nat.mod_lt _ (NeZero.pos q)
    have hcast : ((((acc ⟨i, hi₂⟩).val + c.val * (r ⟨i, hi₂⟩).val) % q : ℕ) : ZMod q) =
        acc ⟨i, hi₂⟩ + c * r ⟨i, hi₂⟩ := by
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt] at hv

private theorem combineRows_ofFn (d : F.Desc) {m n : ℕ} (cs : Fin m → ZMod (F.order d))
    (M : Fin m → Fin n → ZMod (F.order d)) :
    combineRows (F.order d) n (List.ofFn fun i => (cs i).val)
        (List.ofFn fun i => List.ofFn fun j => (M i j).val) =
      List.ofFn fun j => (∑ i : Fin m, cs i * M i j).val := by
  have aux (l : List (ZMod (F.order d) × (Fin n → ZMod (F.order d))))
      (acc : Fin n → ZMod (F.order d)) :
      ((l.map fun p => (p.1.val, List.ofFn fun j => (p.2 j).val)).foldl
          (combineRowsStep (F.order d)) (List.ofFn fun j => (acc j).val)) =
        List.ofFn fun j => (acc j + (l.map fun p => fun k => p.1 * p.2 k).sum j).val := by
    induction l generalizing acc with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons, List.foldl_cons, combineRowsStep_ofFn, ih]
      congr 1
      funext j
      simp [add_assoc]
  have hzip : (List.ofFn fun i => (cs i).val).zip
        (List.ofFn fun i => List.ofFn fun j => (M i j).val) =
      (List.ofFn fun i => (cs i, M i)).map fun p =>
        (p.1.val, List.ofFn fun j => (p.2 j).val) := by
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_map, List.length_ofFn] at hi₂
    simp only [List.getElem_zip, List.getElem_map, List.getElem_ofFn]
  have hrep : List.replicate n 0 = List.ofFn fun _ : Fin n => (0 : ZMod (F.order d)).val := by
    apply List.ext_getElem <;> simp
  rw [combineRows, hzip, hrep, aux]
  congr 1
  funext j
  simp [List.map_ofFn, List.sum_ofFn]

private theorem groupMsmWord_combineRows (d : F.Desc) {m n : ℕ}
    (cs : Fin m → ZMod (F.order d)) (M : Fin m → Fin n → ZMod (F.order d))
    (g0 : Fin n → F.Carrier d) (g' : Fin m → F.Carrier d)
    (hM : ∀ i, ∑ j : Fin n, M i j • g0 j = g' i) :
    F.groupMsmWord d (combineRows (F.order d) n (List.ofFn fun i => (cs i).val)
        (List.ofFn fun i => List.ofFn fun j => (M i j).val))
        (List.ofFn fun j => F.encode d (g0 j)) =
      F.encode d (∑ i : Fin m, cs i • g' i) := by
  rw [combineRows_ofFn, F.groupMsmWord_ofFn]
  congr 1
  simp_rw [Finset.sum_smul, ← smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← hM i, Finset.smul_sum]

private theorem eyeMod_ofFn (d : F.Desc) (n : ℕ) :
    eyeMod (F.order d) n =
      List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
        (if i = j then (1 : ZMod (F.order d)) else 0).val := by
  apply List.ext_getElem (by simp [eyeMod])
  intro i _ hi₂
  simp only [List.length_ofFn] at hi₂
  simp only [eyeMod, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp)
  intro j _ hj₂
  simp only [List.length_ofFn] at hj₂
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  by_cases hij : i = j
  · subst hij
    simp only [decide_true, ↓reduceIte]
    rw [← Nat.cast_one (R := ZMod (F.order d)), ZMod.val_natCast]
  · have hne : decide (i = j) = false := decide_eq_false hij
    rw [hne]
    have hfn : (⟨i, hi₂⟩ : Fin n) ≠ ⟨j, hj₂⟩ := fun h => hij (congrArg Fin.val h)
    simp [hfn, ZMod.val_zero]

private theorem foldRows_ofFn (d : F.Desc) {k n : ℕ}
    (aCoeff bCoeff : ZMod (F.order d))
    (M : Fin (2 ^ (k + 1)) → Fin n → ZMod (F.order d)) :
    foldRows (F.order d) aCoeff.val bCoeff.val
        (List.ofFn fun i => List.ofFn fun j => (M i j).val) =
      List.ofFn fun i : Fin (2 ^ k) => List.ofFn fun j : Fin n =>
        (aCoeff * M (leftIdx i) j + bCoeff * M (rightIdx i) j).val := by
  have hm : (List.ofFn fun i : Fin (2 ^ (k + 1)) =>
      List.ofFn fun j : Fin n => (M i j).val).length / 2 = 2 ^ k := by
    rw [List.length_ofFn, Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  simp only [foldRows, hm, PrimeOrderGroupFamily.take_ofFn_leftIdx,
    PrimeOrderGroupFamily.drop_ofFn_rightIdx]
  apply List.ext_getElem (by simp)
  intro i _ hi₂
  simp only [List.length_ofFn] at hi₂
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  apply List.ext_getElem (by simp)
  intro j _ hj₂
  simp only [List.length_ofFn] at hj₂
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  have hlt : ((M (leftIdx ⟨i, hi₂⟩) ⟨j, hj₂⟩).val * aCoeff.val +
      (M (rightIdx ⟨i, hi₂⟩) ⟨j, hj₂⟩).val * bCoeff.val) % F.order d < F.order d :=
    Nat.mod_lt _ (F.prime_order d).pos
  have hcast : ((((M (leftIdx ⟨i, hi₂⟩) ⟨j, hj₂⟩).val * aCoeff.val +
      (M (rightIdx ⟨i, hi₂⟩) ⟨j, hj₂⟩).val * bCoeff.val) % F.order d : ℕ) : ZMod (F.order d)) =
      aCoeff * M (leftIdx ⟨i, hi₂⟩) ⟨j, hj₂⟩ + bCoeff * M (rightIdx ⟨i, hi₂⟩) ⟨j, hj₂⟩ := by
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    ring
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hlt] at hv

private theorem ipaProveWordStep_round (d : F.Desc) {k n0 : ℕ}
    (gens0 : IPAGens (ZMod (F.order d)) (F.Carrier d) n0)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1)))
    (Mg Mh : Fin (2 ^ (k + 1)) → Fin n0 → ZMod (F.order d))
    (hMg : ∀ i, ∑ j : Fin n0, Mg i j • gens0.g j = gens.g i)
    (hMh : ∀ i, ∑ j : Fin n0, Mh i j • gens0.h j = gens.h i)
    (hU : gens.u = gens0.u)
    (w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1))) :
    F.ipaEvalScalarRound d (gens0.toWord F d)
        (ipaScalarRoundOf (F.order d) n0
          (List.ofFn fun i => List.ofFn fun j => (Mg i j).val)
          (List.ofFn fun i => List.ofFn fun j => (Mh i j).val)
          w.toWord) =
      IPARound.toWord F d (ipaCrossTerms gens w) := by
  have hm : w.toWord.a.length / 2 = 2 ^ k := by
    simp [IPAWitness.toWord, Nat.pow_succ]
  dsimp only [ipaEvalScalarRound, ipaScalarRoundOf]
  rw [hm]
  simp only [IPAGens.toWord, IPAWitness.toWord, ← hU,
    PrimeOrderGroupFamily.take_ofFn_leftIdx, PrimeOrderGroupFamily.drop_ofFn_rightIdx]
  rw [groupMsmWord_combineRows F d _ _ gens0.g _ (fun i => hMg (rightIdx i)),
    groupMsmWord_combineRows F d _ _ gens0.h _ (fun i => hMh (leftIdx i)),
    groupMsmWord_combineRows F d _ _ gens0.g _ (fun i => hMg (leftIdx i)),
    groupMsmWord_combineRows F d _ _ gens0.h _ (fun i => hMh (rightIdx i))]
  simp only [IPARound.toWord, F.smul_encode, F.add_encode, dotProductNat_ofFn, ipaCrossTerms]
  rfl

/-- Inductive agreement between the scalar-prover fold state `st` and `ipaProve gens w xs`. -/
private structure IPAProveFoldMatches (d : F.Desc) {n0 k : ℕ}
    (gens0 : IPAGens (ZMod (F.order d)) (F.Carrier d) n0)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
    (w : IPAWitness (ZMod (F.order d)) (2 ^ k))
    (xs : Fin k → (ZMod (F.order d))ˣ)
    (acc : List IPAScalarRound) (st : IPAProveState) : Prop where
  rounds_eq : st.rounds.reverse.map (F.ipaEvalScalarRound d (gens0.toWord F d)) =
    acc.reverse.map (F.ipaEvalScalarRound d (gens0.toWord F d)) ++
      List.ofFn fun i => IPARound.toWord F d ((ipaProve gens w xs).rounds i)
  finalA_eq : st.w.a.headD 0 = (ipaProve gens w xs).finalA.val
  finalB_eq : st.w.b.headD 0 = (ipaProve gens w xs).finalB.val

private theorem ipaProveWord_fold_aux (d : F.Desc) {n0 : ℕ}
    (gens0 : IPAGens (ZMod (F.order d)) (F.Carrier d) n0) :
    ∀ {k : ℕ} (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
      (Mg Mh : Fin (2 ^ k) → Fin n0 → ZMod (F.order d))
      (_hMg : ∀ i, ∑ j : Fin n0, Mg i j • gens0.g j = gens.g i)
      (_hMh : ∀ i, ∑ j : Fin n0, Mh i j • gens0.h j = gens.h i)
      (_hU : gens.u = gens0.u)
      (w : IPAWitness (ZMod (F.order d)) (2 ^ k))
      (xs : Fin k → (ZMod (F.order d))ˣ) (acc : List IPAScalarRound),
      F.IPAProveFoldMatches d gens0 gens w xs acc
        ((List.ofFn fun i => (xs i).val.val).foldl (ipaProveWordStep (F.order d) n0)
          { gRows := List.ofFn fun i => List.ofFn fun j => (Mg i j).val
            hRows := List.ofFn fun i => List.ofFn fun j => (Mh i j).val
            w := w.toWord
            rounds := acc })
  | 0, gens, Mg, Mh, hMg, hMh, hU, w, xs, acc =>
    ⟨by simp [ipaProve], by simp [ipaProve, IPAWitness.toWord],
      by simp [ipaProve, IPAWitness.toWord]⟩
  | k + 1, gens, Mg, Mh, hMg, hMh, hU, w, xs, acc => by
    -- Fold the row-combination matrices and witness for the first challenge `xs 0`.
    have hxi := invModNat_unit_val (F.prime_order d) (xs 0)
    have hx_val : (xs 0).val.val % F.order d = (xs 0).val.val :=
      Nat.mod_eq_of_lt (ZMod.val_lt _)
    have hfoldG := F.foldRows_ofFn d (xs 0)⁻¹.val (xs 0).val Mg
    have hfoldH := F.foldRows_ofFn d (xs 0).val (xs 0)⁻¹.val Mh
    rw [← hx_val, ← hxi] at hfoldG hfoldH
    let sr0 := ipaScalarRoundOf (F.order d) n0
      (List.ofFn fun i => List.ofFn fun j => (Mg i j).val)
      (List.ofFn fun i => List.ofFn fun j => (Mh i j).val)
      w.toWord
    -- Apply the induction hypothesis on the folded generators, witness, and tail challenges.
    have ih := ipaProveWord_fold_aux d gens0 (ipaFoldGenerators gens (xs 0))
      (fun i j => (xs 0)⁻¹.val * Mg (leftIdx i) j + (xs 0).val * Mg (rightIdx i) j)
      (fun i j => (xs 0).val * Mh (leftIdx i) j + (xs 0)⁻¹.val * Mh (rightIdx i) j)
      (fun i => by
        simp only [ipaFoldGenerators, leftHalf, rightHalf, add_smul, Finset.sum_add_distrib]
        simp_rw [← smul_smul, ← Finset.smul_sum, hMg (leftIdx i), hMg (rightIdx i)])
      (fun i => by
        simp only [ipaFoldGenerators, leftHalf, rightHalf, add_smul, Finset.sum_add_distrib]
        simp_rw [← smul_smul, ← Finset.smul_sum, hMh (leftIdx i), hMh (rightIdx i)])
      hU (ipaFoldWitness w (xs 0)) (Fin.tail xs) (sr0 :: acc)
    have hrnd := F.ipaProveWordStep_round d gens0 gens Mg Mh hMg hMh hU w
    -- Unfold one step of `foldl` and combine `hrnd` with `ih`.
    have hstep : (List.ofFn fun i : Fin (k + 1) => (xs i).val.val).foldl
        (ipaProveWordStep (F.order d) n0)
        { gRows := List.ofFn fun i => List.ofFn fun j => (Mg i j).val
          hRows := List.ofFn fun i => List.ofFn fun j => (Mh i j).val
          w := w.toWord, rounds := acc } =
        (List.ofFn fun i : Fin k => ((Fin.tail xs) i).val.val).foldl
          (ipaProveWordStep (F.order d) n0)
          { gRows := List.ofFn fun i => List.ofFn fun j =>
              ((xs 0)⁻¹.val * Mg (leftIdx i) j + (xs 0).val * Mg (rightIdx i) j).val
            hRows := List.ofFn fun i => List.ofFn fun j =>
              ((xs 0).val * Mh (leftIdx i) j + (xs 0)⁻¹.val * Mh (rightIdx i) j).val
            w := (ipaFoldWitness w (xs 0)).toWord, rounds := sr0 :: acc } := by
      rw [List.ofFn_succ, List.foldl_cons]
      simp only [ipaProveWordStep, hfoldG, hfoldH,
        @ipaFoldWitnessWord_toWord (F.order d) k ⟨F.prime_order d⟩ w (xs 0)]
      rfl
    rw [hstep]
    refine ⟨?_, ih.finalA_eq, ih.finalB_eq⟩
    rw [ih.rounds_eq, List.reverse_cons, List.map_append, List.map_singleton, hrnd,
      List.append_assoc, List.singleton_append]
    congr 1
    simp only [ipaProve, List.ofFn_succ]
    rfl

/-- `ipaProveWord` agrees identically with `(ipaProve gens w xs).toWord F d`. -/
theorem ipaProveWord_toWord (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
    (w : IPAWitness (ZMod (F.order d)) (2 ^ k))
    (xs : Fin k → (ZMod (F.order d))ˣ) :
    F.ipaProveWord d (gens.toWord F d) w.toWord (List.ofFn fun i => (xs i).val.val) =
      (ipaProve gens w xs).toWord F d := by
  -- Discharge the length guard and show `ipaProveInitState` matches the identity-matrix state.
  have hpow : PrimeOrderGroupFamily.pow2Capped (2 ^ k)
      (List.ofFn fun i : Fin k => (xs i).val.val) = 2 ^ k := by
    simpa only [List.length_ofFn] using PrimeOrderGroupFamily.pow2Capped_eq_pow (2 ^ k)
      (List.ofFn fun i : Fin k => (xs i).val.val) (by rw [List.length_ofFn])
  have hok : ipaProveOkLen (gens.toWord F d) w.toWord (List.ofFn fun i => (xs i).val.val) =
      true := by
    simp [ipaProveOkLen, IPAGens.toWord, IPAWitness.toWord, hpow]
  have hwMod (f : Fin (2 ^ k) → ZMod (F.order d)) :
      (List.ofFn fun i => (f i).val).map (· % F.order d) = List.ofFn fun i => (f i).val := by
    simp [List.map_ofFn, Function.comp_def, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  -- Specialize `ipaProveWord_fold_aux` to the identity row matrices and empty round accumulator.
  have haux := F.ipaProveWord_fold_aux d gens gens
    (fun i j => if i = j then (1 : ZMod (F.order d)) else 0)
    (fun i j => if i = j then (1 : ZMod (F.order d)) else 0)
    (fun i => by simp) (fun i => by simp) rfl w xs []
  have hlenG : (gens.toWord F d).g.length = 2 ^ k := by simp [IPAGens.toWord]
  have hinitEq : F.ipaProveInitState d (gens.toWord F d) w.toWord =
      { gRows := List.ofFn fun i : Fin (2 ^ k) => List.ofFn fun j : Fin (2 ^ k) =>
          (if i = j then (1 : ZMod (F.order d)) else 0).val
        hRows := List.ofFn fun i : Fin (2 ^ k) => List.ofFn fun j : Fin (2 ^ k) =>
          (if i = j then (1 : ZMod (F.order d)) else 0).val
        w := w.toWord
        rounds := [] } := by
    simp [ipaProveInitState, IPAWitness.toWord, hlenG, eyeMod_ofFn F d (2 ^ k), hwMod]
  dsimp only [ipaProveWord]
  rw [hok]
  simp only [↓reduceIte, hlenG, hinitEq]
  refine IPAProofWord.ext ?_ haux.finalA_eq haux.finalB_eq
  simpa [IPAProof.toWord] using haux.rounds_eq

/-- Exact completeness of `ipaProveWord` against `ipaVerifyWord` for every recursion depth `k`. -/
theorem ipaVerifyWord_ipaProveWord_eq_true (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
    (w : IPAWitness (ZMod (F.order d)) (2 ^ k))
    (xs : Fin k → (ZMod (F.order d))ˣ) :
    F.ipaVerifyWord d (gens.toWord F d) (F.encode d (ipaCommit gens w))
        (List.ofFn fun i => (xs i).val.val)
        (F.ipaProveWord d (gens.toWord F d) w.toWord (List.ofFn fun i => (xs i).val.val)) =
      true := by
  rw [F.ipaProveWord_toWord d gens w xs, F.ipaVerifyWord_toWord d gens (ipaCommit gens w) xs]
  exact ipaVerify_ipaProve_eq_true gens w xs

end Cslib.Crypto.PrimeOrderGroupFamily
