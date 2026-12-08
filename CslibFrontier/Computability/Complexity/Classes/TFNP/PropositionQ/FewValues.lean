/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.Refinement
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Loop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# One bit versus many bits

Fenner, Fortnow, Naik and Rogers [FennerFortnowNaikRogers2003] show that Q′ already gives
polynomial-time refinements of every total multivalued function in `NP` with a bounded number of
values: if every total `NPbV` function has a refinement in `PF`, then so does every total `NPkV`
function (`Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPkV`,
[FennerFortnowNaikRogers2003], 1995 version, Theorem 7), relative to every oracle language `A`.

The proof removes one value at a time. The values of `x` are compared by the lexicographic order
of fixed-length codes, and a *binary search with a multivalued oracle* finds a word `c x` between
the least and the greatest code: in round `i`, the total single-bit function answering whether
some value lies above the word `π ++ 0 :: 1 ^ r`, or some value lies at or below it, has a
refinement in `PF` under Q′, and its answer extends the prefix `π`. Keeping `c x` and every value
below some value above `c x` gives a total refinement with at most `k - 1` values, which drops the
greatest value unless `c x` is the only value left. After `k - 1` rounds of this, the function is
single-valued, and Lemma 8 (`Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPSV`) applies.

Theorem, lemma and proposition numbers cited here are those of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*; in the 2003 journal version, Theorems
1 and 3 are Theorems 2 and 4.

## Main definitions

* `Cslib.Complexity.NPkVWithOracle`: the functions in `NPMV` relative to `A` with at most `k`
  values at every instance.

## Main results

* `Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPkV`.
* `Cslib.Complexity.propositionQ'_iff_NPkV`: for `k ≥ 2`, Q′ holds exactly when total `NPkV`
  functions have refinements in `PF` ([FennerFortnowNaikRogers2003], 1995 version, Theorem 7). The
  source states this for all `k ≥ 0`; for `k ≤ 1` only the implication from Q′ is known.

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {A : Set (List Bool)}

/-- The class `NPkV` relative to `A`: the functions in `NPMV` relative to `A` with at most `k`
values at every instance. -/
def NPkVWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) (k : ℕ) :
    Set (α → List Bool → Prop) :=
  {R | R ∈ NPMVWithOracle A enc ∧
    ∀ a, ∃ s : Finset (List Bool), s.card ≤ k ∧ ∀ w, R a w → w ∈ s}

/-! ### The lexicographic order on words of one length -/

private theorem cons_le_cons_of_le {a : Bool} {l l' : List Bool} (h : l ≤ l') :
    a :: l ≤ a :: l' := by
  rcases h.lt_or_eq with h | rfl
  · exact le_of_lt (show a :: l < a :: l' from List.Lex.cons h)
  · exact le_rfl

private theorem replicate_false_le : ∀ z : List Bool, List.replicate z.length false ≤ z
  | [] => le_rfl
  | b :: z => by
    rw [List.length_cons, List.replicate_succ]
    cases b
    · exact cons_le_cons_of_le (replicate_false_le z)
    · exact le_of_lt (show false :: _ < true :: z from List.Lex.rel (by decide))

private theorem le_replicate_true : ∀ z : List Bool, z ≤ List.replicate z.length true
  | [] => le_rfl
  | b :: z => by
    rw [List.length_cons, List.replicate_succ]
    cases b
    · exact le_of_lt (show false :: z < true :: _ from List.Lex.rel (by decide))
    · exact cons_le_cons_of_le (le_replicate_true z)

/-- A word of the length of `π ++ 0 :: 1 ^ r` above it is at least `π ++ 1 :: 0 ^ r`. -/
private theorem le_of_lt_append {r : ℕ} :
    ∀ (π z : List Bool), z.length = π.length + 1 + r →
      π ++ false :: List.replicate r true < z → π ++ true :: List.replicate r false ≤ z
  | [], b :: z, hz, h => by
    simp only [List.length_nil, List.length_cons] at hz
    have hzr : z.length = r := by omega
    simp only [List.nil_append] at h ⊢
    cases h with
    | cons h => exact absurd (le_replicate_true z) (hzr ▸ not_le.2 h)
    | rel h =>
      cases b
      · exact absurd h (by decide)
      · exact cons_le_cons_of_le (hzr ▸ replicate_false_le z)
  | a :: π, b :: z, hz, h => by
    simp only [List.length_cons] at hz
    simp only [List.cons_append] at h ⊢
    cases h with
    | cons h => exact cons_le_cons_of_le (le_of_lt_append π z (by omega) h)
    | rel h => exact le_of_lt (show a :: _ < b :: z from List.Lex.rel h)
  | _, [], hz, _ => by simp only [List.length_nil] at hz; omega

/-! ### Codes of values -/

/-- The length of the codes of the values of `x`, for values of length at most `p`. -/
private def codeLength (p : Polynomial ℕ) (x : List Bool) : ℕ := 2 * p.eval x.length + 1

/-- The code of the value `w` with length `m`: `w` framed, padded with `true` to length `m`. -/
private def code (m : ℕ) (w : List Bool) : List Bool :=
  delimit w ++ List.replicate (m - (2 * w.length + 1)) true

private theorem length_code {m : ℕ} {w : List Bool} (h : 2 * w.length + 1 ≤ m) :
    (code m w).length = m := by
  simp only [code, List.length_append, length_delimit, List.length_replicate]
  omega

private theorem code_injective {m : ℕ} {w w' : List Bool} (h : code m w = code m w') : w = w' :=
  (delimit_append_inj h).1

private theorem computableInPolyTime_code :
    ComputableInPolyTime (fun mw : ℕ × List Bool => code mw.1 mw.2)
      (encProd encUnary encBits) encBits := by
  have hones : ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits :=
    ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  unfold code
  fun_prop

/-- Codes of computed values with computed lengths are computed in polynomial time. -/
@[local fun_prop]
private theorem ComputableInPolyTime.code' {β : Type} {encβ : β ↪ List Bool} {n : β → ℕ}
    {w : β → List Bool} (hn : ComputableInPolyTime n encβ encUnary)
    (hw : ComputableInPolyTime w encβ encBits) :
    ComputableInPolyTime (fun b => code (n b) (w b)) encβ encBits :=
  computableInPolyTime_code.comp' (hn.prod hw)

/-- Comparing computed words lexicographically is polynomial time. -/
@[local fun_prop]
private theorem ComputableInPolyTime.lex_le' {β : Type} {encβ : β ↪ List Bool}
    {u w : β → List Bool} (hu : ComputableInPolyTime u encβ encBits)
    (hw : ComputableInPolyTime w encβ encBits) :
    ComputableInPolyTime (fun b => decide (u b ≤ w b)) encβ encBool :=
  ComputableInPolyTime.bits_lex_le.comp' (hu.prod hw)

/-! ### Removing a value -/

/-- **Threshold questions.** Under Q′, for a total `NPMV` function whose values have length at
most `p`, some function computable in polynomial time answers at `delimit x ++ t` with
`[true]` only if some value of `x` has a code above `t`, and with `[false]` only if some value has
a code at or below `t` ([FennerFortnowNaikRogers2003], 1995 version, proof of Theorem 7). -/
private theorem PropositionQ'.exists_threshold (hQ : PropositionQ' A)
    {R : List Bool → List Bool → Prop} (hRM : R ∈ NPMVWithOracle A encBits) {p : Polynomial ℕ}
    (htot : IsTotalSearch R) :
    ∃ up : List Bool → List Bool, ComputableInPolyTimeWithOracle A up encBits encBits ∧
      ∀ y, ∃ z, R (undelimit y) z ∧
        up y = [!decide (code (codeLength p (undelimit y)) z ≤ dropDelimited y)] := by
  obtain ⟨T, ⟨⟨q, hq⟩, VT, hVT, hTV⟩, hTR, hRT⟩ := NPMVWithOracle.exists_FNPWithOracle hRM
  let m : List Bool → ℕ := codeLength p
  have hm : ComputableInPolyTime m encBits encUnary := by unfold m codeLength; fun_prop
  -- The question at `delimit x ++ t`: is some value of `x` above `t`?
  let above : List Bool → List Bool → Bool := fun y s =>
    !decide (code (m (undelimit y)) (undelimit s) ≤ dropDelimited y)
  let G0 : List Bool × List Bool → List Bool → Prop := fun yu s =>
    T (undelimit yu.1) s ∧ yu.2 = [above yu.1 s]
  have hG0 : G0 ∈ FNPWithOracle A (encProd encBits encBits) := by
    refine ⟨⟨q, fun yu s hs => (hq _ _ hs.1).trans (q.eval_mono ?_)⟩,
      fun yus => VT (undelimit yus.1.1, yus.2) && decide (yus.1.2 = [above yus.1.1 yus.2]), ?_,
      fun yu s => ?_⟩
    · have := Encoding.length_undelimit_le yu.1
      simp only [encBits, Function.Embedding.refl_apply, length_encProd]
      omega
    · exact (hVT.preprocess (input := encProd (encProd encBits encBits) encBits)
        (g := fun yus : (List Bool × List Bool) × List Bool => (undelimit yus.1.1, yus.2))
        (by fun_prop)).map_with (output := encBool)
        (g := fun yus b => b && decide (yus.1.2 = [above yus.1.1 yus.2]))
        (by unfold above; fun_prop)
    · simp only [G0, hTV, Bool.and_eq_true, decide_eq_true_eq]
  let B : List Bool → List Bool → Prop := fun y u => ∃ s, G0 (y, u) s
  have hB : B ∈ NPbVWithOracle A encBits := by
    refine ⟨⟨⟨1, fun y u ⟨s, hs⟩ => ?_⟩, searchDomain_mem_NPWithOracle hG0⟩,
      fun y u ⟨s, hs⟩ => ?_⟩
    · rw [show u = [above y s] from hs.2]
      simp only [List.length_singleton, Polynomial.eval_one, le_refl]
    · rw [show u = [above y s] from hs.2]
      rfl
  have htotB : IsTotalSearch B := fun y => by
    obtain ⟨w, hw⟩ := htot (undelimit y)
    obtain ⟨s, hs, -⟩ := hRT _ w hw
    exact ⟨[above y s], s, hs, rfl⟩
  obtain ⟨up, hup, hupB⟩ := propositionQ'_iff_NPbV.1 hQ B hB htotB
  obtain ⟨up, hup, hupB⟩ := propositionQ'_iff_NPbV.1 hQ B hB htotB
  refine ⟨up, hup, fun y => ?_⟩
  obtain ⟨s, hs, hus⟩ := hupB y
  exact ⟨_, hTR _ _ hs, hus⟩

/-- **Binary search with a multivalued oracle.** Under Q′, for a total `NPMV` function whose
values have length at most `p`, some function computable in polynomial time returns a word between
the least and the greatest code of a value ([FennerFortnowNaikRogers2003], 1995 version, proof of
Theorem 7). -/
private theorem PropositionQ'.exists_between (hQ : PropositionQ' A)
    {R : List Bool → List Bool → Prop} (hRM : R ∈ NPMVWithOracle A encBits) {p : Polynomial ℕ}
    (hp : ∀ x w, R x w → w.length ≤ p.eval (encBits x).length) (htot : IsTotalSearch R) :
    ∃ c : List Bool → List Bool, ComputableInPolyTimeWithOracle A c encBits encBits ∧
      ∀ x, (∃ v, R x v ∧ c x ≤ code (codeLength p x) v) ∧
        ∃ v, R x v ∧ code (codeLength p x) v ≤ c x := by
  let m : List Bool → ℕ := codeLength p
  have hm : ComputableInPolyTime m encBits encUnary := by unfold m codeLength; fun_prop
  have hpx : ∀ x w, R x w → 2 * w.length + 1 ≤ m x := fun x w h => by
    have := hp x w h
    simp only [encBits, Function.Embedding.refl_apply] at this
    simp only [m, codeLength]
    omega
  obtain ⟨up, hup, hupB⟩ := hQ.exists_threshold hRM (p := p) htot
  -- The binary search: extend the prefix by the answer at `π ++ 0 :: 1 ^ r`.
  let ask : List Bool × List Bool → List Bool := fun xπ =>
    delimit xπ.1 ++ (xπ.2 ++ false :: List.replicate (m xπ.1 - xπ.2.length - 1) true)
  let round : List Bool → List Bool → List Bool := fun x π =>
    π ++ [(up (ask (x, π))).headD false]
  let c : List Bool → List Bool := fun x => (round x)^[m x] []
  have hc : ComputableInPolyTimeWithOracle A c encBits encBits := by
    have hones : ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits :=
      ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
    exact ComputableInPolyTimeWithOracle.iterate_bit (input := encBits) (encσ := encBits)
      (hup.map (g := fun w => w.headD false) (by fun_prop))
      (req := ask) (by unfold ask; fun_prop)
      (upd := fun p : (List Bool × List Bool) × Bool => p.1.2 ++ [p.2]) (by fun_prop)
      (init := fun _ => []) (ComputableInPolyTime.const []) hm
      (fun _ i π => π.length = i) (fun _ => rfl) (fun a i π b _ h => by simp [h])
      hm.polyBounded_length (fun a i π hi h => by simpa [encUnary_apply, h] using hi)
  -- After `i` rounds, the prefix lies between the codes of two values.
  have hsearch : ∀ x i, i ≤ m x → ((round x)^[i] []).length = i ∧
      (∃ v, R x v ∧ (round x)^[i] [] ++ List.replicate (m x - i) false ≤ code (m x) v) ∧
      (∃ v, R x v ∧ code (m x) v ≤ (round x)^[i] [] ++ List.replicate (m x - i) true) := by
    intro x i
    induction i with
    | zero =>
      intro _
      obtain ⟨v, hv⟩ := htot x
      have hlen := length_code (hpx x v hv)
      refine ⟨rfl, ⟨v, hv, ?_⟩, ⟨v, hv, ?_⟩⟩
      · simpa [hlen] using replicate_false_le (code (m x) v)
      · simpa [hlen] using le_replicate_true (code (m x) v)
    | succ i ih =>
      intro hi
      obtain ⟨hlen, ⟨v, hv, hlo⟩, ⟨v', hv', hhi⟩⟩ := ih (by omega)
      set π := (round x)^[i] [] with hπ
      obtain ⟨z, hz, hus⟩ := hupB (ask (x, π))
      replace hz : R x z := by simpa [ask, undelimit_delimit_append] using hz
      have hlenz := length_code (hpx x _ hz)
      have hsplit : m x - i = m x - (i + 1) + 1 := by omega
      have hb : (up (ask (x, π))).headD false =
          !decide (code (m x) z ≤ π ++ false :: List.replicate (m x - i - 1) true) := by
        rw [hus, List.headD_cons]
        simp only [ask, undelimit_delimit_append, dropDelimited_delimit_append, hlen]
        rfl
      rw [Function.iterate_succ_apply', ← hπ]
      simp only [round]
      rw [hsplit, List.replicate_succ] at hlo hhi
      rw [hb]
      refine ⟨by simp [hlen], ?_⟩
      cases hbit : decide (code (m x) z ≤
          π ++ false :: List.replicate (m x - i - 1) true)
      · -- Some value lies above `π ++ 0 :: 1 ^ r`.
        have hlt := not_le.1 (of_decide_eq_false hbit)
        have := le_of_lt_append π _ (by rw [hlenz, hlen]; omega) hlt
        refine ⟨⟨_, hz, ?_⟩, ⟨v', hv', ?_⟩⟩
        · simpa [List.append_assoc, show m x - i - 1 = m x - (i + 1) by omega] using this
        · simpa [List.append_assoc] using hhi
      · -- Some value lies at or below `π ++ 0 :: 1 ^ r`.
        have hle := of_decide_eq_true hbit
        refine ⟨⟨v, hv, ?_⟩, ⟨_, hz, ?_⟩⟩
        · simpa [List.append_assoc] using hlo
        · simpa [List.append_assoc, show m x - i - 1 = m x - (i + 1) by omega] using hle
  have hcbound : ∀ x, (∃ v, R x v ∧ c x ≤ code (m x) v) ∧ ∃ v, R x v ∧ code (m x) v ≤ c x := by
    intro x
    obtain ⟨-, ⟨v, hv, hlo⟩, ⟨v', hv', hhi⟩⟩ := hsearch x (m x) le_rfl
    simp only [Nat.sub_self, List.replicate_zero, List.append_nil] at hlo hhi
    exact ⟨⟨v, hv, hlo⟩, ⟨v', hv', hhi⟩⟩
  exact ⟨c, hc, hcbound⟩

/-- Keeping the values equal to `c x` or below some value above `c x` gives a function in `NPMV`,
when `c` is computable in polynomial time: a certificate consists of certificates for the value and
for a larger value. -/
private theorem mem_NPMVWithOracle_below {R : List Bool → List Bool → Prop}
    (hRM : R ∈ NPMVWithOracle A encBits) {p : Polynomial ℕ}
    (hp : ∀ x w, R x w → w.length ≤ p.eval (encBits x).length) {c : List Bool → List Bool}
    (hc : ComputableInPolyTimeWithOracle A c encBits encBits) :
    (fun x y => R x y ∧ (code (codeLength p x) y = c x ∨ ∃ z, R x z ∧
      c x < code (codeLength p x) z ∧ code (codeLength p x) y < code (codeLength p x) z)) ∈
      NPMVWithOracle A encBits := by
  obtain ⟨T, ⟨⟨q, hq⟩, VT, hVT, hTV⟩, hTR, hRT⟩ := NPMVWithOracle.exists_FNPWithOracle hRM
  let m : List Bool → ℕ := codeLength p
  have hm : ComputableInPolyTime m encBits encUnary := by unfold m codeLength; fun_prop
  let R' : List Bool → List Bool → Prop := fun x y => R x y ∧ (code (m x) y = c x ∨
    ∃ z, R x z ∧ c x < code (m x) z ∧ code (m x) y < code (m x) z)
  refine ⟨⟨p, fun x y h => hp x y h.1⟩, ?_⟩
  let G : List Bool × List Bool → List Bool → Prop := fun xy cert =>
    cert.length ≤ (3 * q + 1).eval xy.1.length ∧ T xy.1 (undelimit cert) ∧
      undelimit (undelimit cert) = xy.2 ∧ (code (m xy.1) xy.2 = c xy.1 ∨
        T xy.1 (dropDelimited cert) ∧
          c xy.1 < code (m xy.1) (undelimit (dropDelimited cert)) ∧
          code (m xy.1) xy.2 < code (m xy.1) (undelimit (dropDelimited cert)))
  have hG : G ∈ FNPWithOracle A (encProd encBits encBits) := by
    refine ⟨⟨3 * q + 1, fun xy cert h => h.1.trans (Polynomial.eval_mono _ ?_)⟩,
      fun xyc => decide (xyc.2.length ≤ (3 * q + 1).eval xyc.1.1.length) &&
        VT (xyc.1.1, undelimit xyc.2) &&
        decide (undelimit (undelimit xyc.2) = xyc.1.2) &&
        (decide (code (m xyc.1.1) xyc.1.2 = c xyc.1.1) ||
          VT (xyc.1.1, dropDelimited xyc.2) &&
            !decide (code (m xyc.1.1) (undelimit (dropDelimited xyc.2)) ≤ c xyc.1.1) &&
            !decide (code (m xyc.1.1) (undelimit (dropDelimited xyc.2)) ≤
              code (m xyc.1.1) xyc.1.2)), ?_, fun xy cert => ?_⟩
    · simp only [encBits, Function.Embedding.refl_apply, length_encProd]
      omega
    · have h1 := hVT.preprocess (input := encProd (encProd encBits encBits) encBits)
        (g := fun xyc : (List Bool × List Bool) × List Bool => (xyc.1.1, undelimit xyc.2))
        (by fun_prop)
      have h2 := hVT.preprocess (input := encProd (encProd encBits encBits) encBits)
        (g := fun xyc : (List Bool × List Bool) × List Bool => (xyc.1.1, dropDelimited xyc.2))
        (by fun_prop)
      have h3 := hc.preprocess (input := encProd (encProd encBits encBits) encBits)
        (g := fun xyc : (List Bool × List Bool) × List Bool => xyc.1.1) (by fun_prop)
      exact ((h1.prod h2).prod h3).map_with (output := encBool)
        (g := fun xyc bbc => decide (xyc.2.length ≤ (3 * q + 1).eval xyc.1.1.length) &&
          bbc.1.1 && decide (undelimit (undelimit xyc.2) = xyc.1.2) &&
          (decide (code (m xyc.1.1) xyc.1.2 = bbc.2) ||
            bbc.1.2 && !decide (code (m xyc.1.1) (undelimit (dropDelimited xyc.2)) ≤ bbc.2) &&
              !decide (code (m xyc.1.1) (undelimit (dropDelimited xyc.2)) ≤
                code (m xyc.1.1) xyc.1.2))) (by fun_prop)
    · simp only [G, hTV, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not, not_le, and_assoc]
  have : searchDomain G = {xy : List Bool × List Bool | R' xy.1 xy.2} := by
    ext ⟨x, y⟩
    simp only [mem_searchDomain, Set.mem_ofPred_eq, G, R']
    constructor
    · rintro ⟨cert, -, h1, rfl, h2 | ⟨h2, h3, h4⟩⟩
      · exact ⟨hTR _ _ h1, .inl h2⟩
      · exact ⟨hTR _ _ h1, .inr ⟨_, hTR _ _ h2, h3, h4⟩⟩
    · rintro ⟨hy, h⟩
      obtain ⟨t₁, ht₁, rfl⟩ := hRT _ _ hy
      have hq₁ := hq _ _ ht₁
      simp only [encBits, Function.Embedding.refl_apply] at hq₁
      rcases h with h | ⟨z, hz, h1, h2⟩
      · refine ⟨delimit t₁, ?_, by simpa using ht₁, by simp, .inl h⟩
        simp only [length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_one]
        omega
      · obtain ⟨t₂, ht₂, rfl⟩ := hRT _ _ hz
        have hq₂ := hq _ _ ht₂
        simp only [encBits, Function.Embedding.refl_apply] at hq₂
        refine ⟨delimit t₁ ++ t₂, ?_, by simpa [undelimit_delimit_append] using ht₁,
          by simp [undelimit_delimit_append], .inr ⟨by simpa [dropDelimited_delimit_append]
            using ht₂, by simpa [dropDelimited_delimit_append] using h1,
            by simpa [dropDelimited_delimit_append] using h2⟩⟩
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_one]
        omega
  exact this ▸ searchDomain_mem_NPWithOracle hG

/-- **One value fewer.** Under Q′, a total function in `NPkV` with at most `k + 2` values has a
total refinement in `NPkV` with at most `k + 1` values. -/
private theorem PropositionQ'.exists_refinement_succ (hQ : PropositionQ' A) {k : ℕ}
    {R : List Bool → List Bool → Prop} (hR : R ∈ NPkVWithOracle A encBits (k + 2))
    (htot : IsTotalSearch R) :
    ∃ R' ∈ NPkVWithOracle A encBits (k + 1), IsTotalSearch R' ∧ ∀ x w, R' x w → R x w := by
  classical
  obtain ⟨hRM, hfin⟩ := hR
  obtain ⟨p, hp⟩ := hRM.1
  obtain ⟨c, hc, hcbound⟩ := hQ.exists_between hRM hp htot
  let m : List Bool → ℕ := codeLength p
  -- Keep `c x` and every value below some value above `c x`.
  refine ⟨_, ⟨mem_NPMVWithOracle_below hRM hp hc, fun x => ?_⟩, fun x => ?_, fun x y h => h.1⟩
  · -- At most `k + 1` values.
    obtain ⟨s, hs, hRs⟩ := hfin x
    by_cases habove : ∃ z, R x z ∧ c x < code (m x) z
    · obtain ⟨z₀, hz₀, hcz₀⟩ := habove
      obtain ⟨vmax, hvmax, hmax⟩ := (s.filter (R x)).exists_max_image (code (m x))
        ⟨z₀, Finset.mem_filter.2 ⟨hRs _ hz₀, hz₀⟩⟩
      have hvmax' := (Finset.mem_filter.1 hvmax).2
      refine ⟨(s.filter (R x)).erase vmax, ?_, fun y hy => ?_⟩
      · have := Finset.card_erase_of_mem hvmax
        have := Finset.card_filter_le s (R x)
        omega
      · refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨hRs _ hy.1, hy.1⟩⟩
        rintro rfl
        rcases hy.2 with h | ⟨z, hz, -, h⟩
        · have := hmax z₀ (Finset.mem_filter.2 ⟨hRs _ hz₀, hz₀⟩)
          exact absurd (h ▸ hcz₀) (not_lt.2 this)
        · exact absurd (hmax z (Finset.mem_filter.2 ⟨hRs _ hz, hz⟩)) (not_le.2 h)
    · push Not at habove
      refine ⟨s.filter fun y => R x y ∧ code (m x) y = c x, ?_, fun y hy => ?_⟩
      · refine (Finset.card_le_one.2 fun y hy y' hy' => ?_).trans (by omega)
        obtain ⟨-, hy, h⟩ := Finset.mem_filter.1 hy
        obtain ⟨-, hy', h'⟩ := Finset.mem_filter.1 hy'
        exact code_injective (h.trans h'.symm)
      · rcases hy.2 with h | ⟨z, hz, h, -⟩
        · exact Finset.mem_filter.2 ⟨hRs _ hy.1, hy.1, h⟩
        · exact absurd (habove z hz) (not_le.2 h)
  · -- Totality.
    obtain ⟨⟨v, hv, hcv⟩, ⟨v', hv', hv'c⟩⟩ := hcbound x
    by_cases habove : ∃ z, R x z ∧ c x < code (m x) z
    · obtain ⟨z, hz, hcz⟩ := habove
      exact ⟨v', hv', .inr ⟨z, hz, hcz, lt_of_le_of_lt hv'c hcz⟩⟩
    · push Not at habove
      exact ⟨v, hv, .inl (le_antisymm (habove v hv) hcv)⟩

/-- **Under Q′, total functions with a bounded number of values have refinements in `PF`**,
relative to every oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 7, the implication
from `NPbV_t ⊆c PF`, which is Q′ by `Cslib.Complexity.propositionQ'_iff_NPbV`). -/
theorem PropositionQ'.polyTimeSelectable_of_NPkV (hQ : PropositionQ' A) (k : ℕ)
    {R : List Bool → List Bool → Prop} (hR : R ∈ NPkVWithOracle A encBits k)
    (htot : IsTotalSearch R) : PolyTimeSelectableWithOracle A encBits R := by
  induction k generalizing R with
  | zero =>
    obtain ⟨w, hw⟩ := htot []
    obtain ⟨s, hs, hRs⟩ := hR.2 []
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 (by omega)
    exact absurd (hRs w hw) (Finset.notMem_empty w)
  | succ k ih =>
    rcases k with _ | k
    · -- One value: a single-valued function, and Lemma 8.
      refine hQ.polyTimeSelectable_of_NPSV ⟨hR.1, fun x w w' hw hw' => ?_⟩ htot
      obtain ⟨s, hs, hRs⟩ := hR.2 x
      exact Finset.card_le_one.1 hs _ (hRs w hw) _ (hRs w' hw')
    · obtain ⟨R', hR', htot', hR'R⟩ := hQ.exists_refinement_succ hR htot
      obtain ⟨f, hf, hfR'⟩ := ih hR' htot'
      exact ⟨f, hf, fun x => hR'R x _ (hfR' x)⟩

/-- **For `k ≥ 2`, Q′ holds exactly when total `NPkV` functions have refinements in `PF`**,
relative to every oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 7, with Theorem 3,
(1) ⇔ (3)). The source states the equivalence for all `k ≥ 0`; for `k ≤ 1` only the implication from
Q′ (`Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPkV`) is known, since a total `NPbV`
function may have two values. -/
theorem propositionQ'_iff_NPkV {k : ℕ} (hk : 2 ≤ k) :
    PropositionQ' A ↔ ∀ R ∈ NPkVWithOracle A encBits k, IsTotalSearch R →
      PolyTimeSelectableWithOracle A encBits R := by
  refine ⟨fun hQ R hR htot => hQ.polyTimeSelectable_of_NPkV k hR htot,
    fun h => propositionQ'_iff_NPbV.2 fun R ⟨hRM, hbit⟩ htot => h R ⟨hRM, fun x => ?_⟩ htot⟩
  refine ⟨{[false], [true]}, (Finset.card_le_two).trans hk, fun w hw => ?_⟩
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (hbit x w hw)
  cases b <;> simp

end Cslib.Complexity
