/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Collapse
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Relativizations of `NP` versus `coNP`

Baker, Gill and Solovay [BakerGillSolovay1975] show (Theorems 1 and 3) that the `NP =? coNP`
question cannot be settled by relativizing techniques: there is an oracle relative to which `NP` and
`coNP` coincide, and another relative to which they differ.

Relative to any `PSPACE`-complete oracle `A` (such as `encQBF '' TQBF`), `NP^A = PSPACE`
(`Cslib.Complexity.NPWithOracle_eq_PSPACE`), and since `PSPACE` is closed under complement,
`coNP^A = PSPACE` as well (`Cslib.Complexity.coNPWithOracle_eq_PSPACE`), yielding the collapse
`NP^TQBF = coNP^TQBF` (`Cslib.Complexity.NPWithOracle_image_TQBF_eq_coNPWithOracle`).

For the separation (`Cslib.Complexity.exists_NPWithOracle_ne_coNPWithOracle`), we construct an
oracle `B` in stages so that `unaryLengthLanguage B ∉ coNPWithOracle B encBits` while
`unaryLengthLanguage B ∈ NPWithOracle B encBits` holds for every `B`. At stage `n`, a candidate
`NP` verifier `V` for `(unaryLengthLanguage B)ᶜ` with certificate polynomial `p` and clock
`clock n < 2 ^ n` is tested against the current finite oracle `S` (which contains no words of
length `n`):
* if some certificate `w` of length `p(n)` makes `V^S(1ⁿ, w) = true`, we freeze the `< 2 ^ n`
  words queried along `(1ⁿ, w)` and insert an unqueried word of length `n` into `B`, placing `1ⁿ`
  into `unaryLengthLanguage B` while keeping `V^B(1ⁿ, w) = true`;
* if every certificate `w` of length `p(n)` gives `V^S(1ⁿ, w) = false`, we freeze all queries made
  across all `2 ^ p(n)` certificates and add no word of length `n`, leaving `1ⁿ` outside
  `unaryLengthLanguage B` while keeping `V^B(1ⁿ, w) = false` for every `w`.

## Main definitions

* `Cslib.Complexity.coNPWithOracle`: complements of languages in `NPWithOracle`.

## Main results

* `Cslib.Complexity.coNP_subset_coNPWithOracle`,
  `Cslib.Complexity.coNPWithOracle_eq_coNP`,
  `Cslib.Complexity.coNPWithOracle_empty`: unrelativized inclusion, `P`-oracle lowness, and empty
  oracle recovery.
* `Cslib.Complexity.coNPWithOracle_eq_PSPACE`,
  `Cslib.Complexity.NPWithOracle_eq_coNPWithOracle`,
  `Cslib.Complexity.NPWithOracle_image_TQBF_eq_coNPWithOracle`,
  `Cslib.Complexity.exists_NPWithOracle_eq_coNPWithOracle`: collapse of `NP` and `coNP` relative to
  `PSPACE`-complete oracles and `TQBF`.
* `Cslib.Complexity.exists_unaryLengthLanguage_notMem_coNPWithOracle`: some oracle's unary length
  language is not in `coNP` relative to that oracle.
* `Cslib.Complexity.exists_NPWithOracle_ne_coNPWithOracle`: relative to some oracle, `NP ≠ coNP`.
* `Cslib.Complexity.baker_gill_solovay_coNP`: the two-sided relativization barrier for `NP =? coNP`
  ([Baker, Gill and Solovay, Theorems 1 and 3][BakerGillSolovay1975]).

## References

* [T. Baker, J. Gill, R. Solovay, *Relativizations of the P =? NP Question*][BakerGillSolovay1975]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Probability

variable {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}

/-! ### `coNP` relative to an oracle -/

/-- The class `coNP` relative to an oracle language `A`, with respect to the instance encoding
`enc`: a problem belongs to `coNPWithOracle A enc` when its complement belongs to
`NPWithOracle A enc`. -/
@[expose]
def coNPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | Lᶜ ∈ NPWithOracle A enc}

theorem mem_coNPWithOracle {L : Set α} :
    L ∈ coNPWithOracle A enc ↔ Lᶜ ∈ NPWithOracle A enc :=
  Iff.rfl

@[simp]
theorem compl_mem_coNPWithOracle {L : Set α} :
    Lᶜ ∈ coNPWithOracle A enc ↔ L ∈ NPWithOracle A enc := by
  simp [coNPWithOracle]

/-- `P` relative to `A` lies inside `coNP` relative to `A`. -/
theorem PWithOracle_subset_coNPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ coNPWithOracle A enc := fun _ hL =>
  PWithOracle_subset_NPWithOracle A enc (compl_mem_PWithOracle hL)

/-- Unrelativized `coNP` lies inside `coNP` relative to any oracle. -/
theorem coNP_subset_coNPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    coNP enc ⊆ coNPWithOracle A enc := fun _ hL =>
  NP_subset_NPWithOracle A enc hL

/-- An oracle in `P` adds nothing to `coNP`. -/
theorem coNPWithOracle_eq_coNP (hA : A ∈ P encBits) (enc : α ↪ List Bool) :
    coNPWithOracle A enc = coNP enc := by
  simp only [coNPWithOracle, NPWithOracle_eq_NP hA, coNP]

/-- `coNP` relative to the empty oracle is `coNP`. -/
@[simp]
theorem coNPWithOracle_empty (enc : α ↪ List Bool) :
    coNPWithOracle ∅ enc = coNP enc :=
  coNPWithOracle_eq_coNP empty_mem_P enc

/-- `coNP` relative to an oracle in `PSPACE` lies within `PSPACE`. -/
theorem coNPWithOracle_subset_PSPACE (hA : A ∈ PSPACE encBits) :
    coNPWithOracle A enc ⊆ PSPACE enc := fun _ hL => by
  simpa only [compl_compl] using compl_mem_PSPACE (NPWithOracle_subset_PSPACE hA hL)

/-! ### Collapse relative to `TQBF` -/

/-- **Relative to a `PSPACE`-complete oracle, `coNP = PSPACE`.** -/
theorem coNPWithOracle_eq_PSPACE (hA : PSPACEComplete encBits A) (enc : α ↪ List Bool) :
    coNPWithOracle A enc = PSPACE enc := by
  ext L
  simp only [coNPWithOracle, Set.mem_ofPred_eq, NPWithOracle_eq_PSPACE hA enc]
  exact ⟨fun h => by simpa only [compl_compl] using compl_mem_PSPACE h, compl_mem_PSPACE⟩

/-- **Relative to a `PSPACE`-complete oracle, `NP = coNP`.** -/
theorem NPWithOracle_eq_coNPWithOracle (hA : PSPACEComplete encBits A) (enc : α ↪ List Bool) :
    NPWithOracle A enc = coNPWithOracle A enc :=
  (NPWithOracle_eq_PSPACE hA enc).trans (coNPWithOracle_eq_PSPACE hA enc).symm

/-- **Baker–Gill–Solovay `coNP` collapse** [BakerGillSolovay1975]: relative to the encoded true
closed quantified Boolean formulas, `NP` and `coNP` coincide for every encoding of instances. -/
theorem NPWithOracle_image_TQBF_eq_coNPWithOracle (enc : α ↪ List Bool) :
    NPWithOracle (encQBF '' TQBF) enc = coNPWithOracle (encQBF '' TQBF) enc :=
  NPWithOracle_eq_coNPWithOracle image_TQBF_pspaceComplete enc

/-- Relative to some oracle language, `NP = coNP`. -/
theorem exists_NPWithOracle_eq_coNPWithOracle :
    ∃ A : Set (List Bool), NPWithOracle A encBits = coNPWithOracle A encBits :=
  ⟨_, NPWithOracle_image_TQBF_eq_coNPWithOracle encBits⟩

/-! ### Stage diagonalization separating `NP` from `coNP` -/

/-- `Polynomial ℕ` is countable via the injective map sending `p` to its coefficient list up to
`p.natDegree` (kept as an explicit `theorem` rather than a global orphan instance). -/
theorem countablePolynomialNat : Countable (Polynomial ℕ) :=
  Function.Injective.countable
    (f := fun p : Polynomial ℕ => List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i)
    fun p q h => by
      have hd : p.natDegree = q.natDegree := by
        simpa using congrArg List.length h
      ext j
      by_cases hj : j < p.natDegree + 1
      · have h1 := congrArg (fun l : List ℕ => l.getD j 0) h
        have hg1 :
            (List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i).getD j 0 = p.coeff j := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj),
            Option.getD_some, List.getElem_ofFn]
        have hg2 :
            (List.ofFn fun i : Fin (q.natDegree + 1) => q.coeff i).getD j 0 = q.coeff j := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
            (by simp only [List.length_ofFn]; omega), Option.getD_some, List.getElem_ofFn]
        exact hg1.symm.trans (h1.trans hg2)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

namespace CoNPDiagonal

private theorem instCountablePolynomialNat : Countable (Polynomial ℕ) := countablePolynomialNat
attribute [local instance] instCountablePolynomialNat

/-- A candidate `NP` verifier on unary instances `1ⁿ`: a finite-control oracle machine with clock
constants `c, d` and certificate-length polynomial `p`. -/
private abbrev Candidate : Type :=
  Σ k st : ℕ, MultiTapePTM k Bool (Fin st) Unit × ℕ × ℕ × Polynomial ℕ

private def Candidate.certPoly (cand : Candidate) : Polynomial ℕ :=
  cand.2.2.2.2.2

private def Candidate.clock (cand : Candidate) (n : ℕ) : ℕ :=
  cand.2.2.2.1 * (2 * n + 1 + cand.certPoly.eval n + 1) ^ cand.2.2.2.2.1

private def Candidate.acceptProg (cand : Candidate) (n : ℕ) (w : List Bool) :
    WordQueryComp Unit Bool :=
  (fun out => decide (out = [true])) <$>
    cand.2.2.1.run (pure false) (fun op word => OracleComp.query (op, word))
      (cand.clock n) (encProd encBits encBits (List.replicate n true, w))

private theorem Candidate.length_queriesWith_le (cand : Candidate) (n : ℕ) (w : List Bool)
    (B : Set (List Bool)) :
    (OracleComp.queriesWith (languageOracle B) (cand.acceptProg n w)).length ≤ cand.clock n := by
  simp only [acceptProg, MultiTapePTM.run, MultiTapePTM.runFrom, OracleComp.queriesWith_map]
  exact MultiTapeMachine.length_queriesWith_runConfigFrom_le cand.2.2.1
    (fun choices => choices false) _ _ _

private theorem Candidate.eventually_clock_lt (cand : Candidate) :
    ∀ᶠ n in Filter.atTop, cand.clock n < 2 ^ n :=
  PolynomiallyBounded.eventually_lt_two_pow (f := cand.clock)
    (by unfold Candidate.clock; fun_prop)

/-- One stage defeats a candidate `NP` verifier claiming to recognize `(unaryLengthLanguage B)ᶜ` on
`1ⁿ`. -/
private theorem stage (cand : Candidate) (S : Set (List Bool)) (m : ℕ)
    (hS : ∀ w ∈ S, w.length ≤ m) :
    ∃ (m' : ℕ) (S' : Set (List Bool)), m < m' ∧ S ⊆ S' ∧ (∀ w ∈ S', w.length ≤ m') ∧
      (∀ w ∈ S', w.length ≤ m → w ∈ S) ∧
      ∃ n, ∀ B : Set (List Bool), (∀ w, w.length ≤ m' → (w ∈ B ↔ w ∈ S')) →
        ¬((∃ w : List Bool, w.length = cand.certPoly.eval n ∧
            OracleComp.interpret (m := Id) (languageOracle B) (cand.acceptProg n w) = true) ↔
          ¬∃ v ∈ B, v.length = n) := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp cand.eventually_clock_lt
  set n := max N (m + 1)
  have hmn : m < n := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
  have hclock : cand.clock n < 2 ^ n := hN n (le_max_left _ _)
  let L := cand.certPoly.eval n
  by_cases hex : ∃ u : Fin L → Bool,
      OracleComp.interpret (m := Id) (languageOracle S) (cand.acceptProg n (List.ofFn u)) = true
  · -- Some certificate accepts `1ⁿ` against `S`: freeze its queries and insert an unqueried word.
    obtain ⟨u₀, hu₀⟩ := hex
    set wcert := List.ofFn u₀
    set Q := (OracleComp.queriesWith (languageOracle S) (cand.acceptProg n wcert)).map Prod.snd
      with hQ
    have hQlen : Q.length < 2 ^ n := by
      rw [hQ, List.length_map]
      exact (cand.length_queriesWith_le n wcert S).trans_lt hclock
    obtain ⟨w₀, hw₀n, hw₀Q⟩ := BitString.exists_length_eq_notMem Q n hQlen
    set m' := n + (Q.map List.length).sum
    have hQm' : ∀ v ∈ Q, v.length ≤ m' := fun v hv =>
      (List.le_sum_of_mem (List.mem_map_of_mem hv)).trans (Nat.le_add_left _ _)
    refine ⟨m', insert w₀ S, by omega, Set.subset_insert _ _, fun v hv => ?_,
      fun v hv hvm => hv.resolve_left fun h => absurd (h ▸ hvm) (by omega),
      n, fun B hB => ?_⟩
    · rcases hv with rfl | hv
      · omega
      · exact (hS v hv).trans (by omega)
    · have hagree : ∀ q ∈ OracleComp.queriesWith (languageOracle S) (cand.acceptProg n wcert),
          q.2 ∈ B ↔ q.2 ∈ S := by
        intro q hq
        have hqQ : q.2 ∈ Q := List.mem_map_of_mem hq
        rw [hB _ (hQm' _ hqQ)]
        exact ⟨fun h => h.resolve_left fun h' => hw₀Q (h' ▸ hqQ), Or.inr⟩
      have haccB : OracleComp.interpret (m := Id) (languageOracle B) (cand.acceptProg n wcert) =
          true := by
        rw [(interpret_languageOracle_congr (cand.acceptProg n wcert) hagree).1]
        exact hu₀
      have hw₀B : w₀ ∈ B := (hB w₀ (by omega)).mpr (Set.mem_insert w₀ S)
      intro hiff
      exact hiff.mp ⟨wcert, List.length_ofFn, haccB⟩ ⟨w₀, hw₀B, hw₀n⟩
  · -- Every certificate rejects `1ⁿ` against `S`: freeze all queries and keep `S` unchanged.
    let qSum (u : Fin L → Bool) : ℕ :=
      (((OracleComp.queriesWith (languageOracle S) (cand.acceptProg n (List.ofFn u))).map
        Prod.snd).map List.length).sum
    set m' := n + ∑ u : Fin L → Bool, qSum u
    refine ⟨m', S, by omega, Set.Subset.rfl, fun v hv => (hS v hv).trans (by omega),
      fun _ hv _ => hv, n, fun B hB => ?_⟩
    have hnoB : ¬∃ v ∈ B, v.length = n := by
      rintro ⟨v, hvB, hvn⟩
      have hvS : v ∈ S := (hB v (by omega)).mp hvB
      exact absurd (hS v hvS) (by omega)
    intro hiff
    obtain ⟨w, hwl, hwB⟩ := hiff.mpr hnoB
    let u : Fin L → Bool := BitString.ofList L w
    have huw : List.ofFn u = w := BitString.ofFn_ofList hwl
    have hagree : ∀ q ∈ OracleComp.queriesWith (languageOracle S)
        (cand.acceptProg n (List.ofFn u)), q.2 ∈ B ↔ q.2 ∈ S := by
      intro q hq
      have hqu : q.2.length ≤ qSum u :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hq))
      have husum : qSum u ≤ ∑ u' : Fin L → Bool, qSum u' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      exact hB q.2 (by omega)
    rw [← huw, (interpret_languageOracle_congr (cand.acceptProg n (List.ofFn u)) hagree).1] at hwB
    exact hex ⟨u, hwB⟩

/-- Diagonalize across all candidate `NP` verifiers at once. -/
private theorem exists_oracle :
    ∃ B : Set (List Bool), ∀ cand : Candidate, ∃ n,
      ¬((∃ w : List Bool, w.length = cand.certPoly.eval n ∧
          OracleComp.interpret (m := Id) (languageOracle B) (cand.acceptProg n w) = true) ↔
        ¬∃ v ∈ B, v.length = n) := by
  classical
  rcases isEmpty_or_nonempty Candidate with _ | _
  · exact ⟨∅, isEmptyElim⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Candidate
  let Data := { p : ℕ × Set (List Bool) // ∀ w ∈ p.2, w.length ≤ p.1 }
  have hstep (k : ℕ) (p : Data) := stage (e k) p.val.2 p.val.1 p.property
  let seq : ℕ → Data := Nat.rec ⟨(0, ∅), fun _ hw => False.elim hw⟩ fun k p =>
    ⟨((hstep k p).choose, (hstep k p).choose_spec.choose),
      (hstep k p).choose_spec.choose_spec.2.2.1⟩
  have hmono (k : ℕ) : (seq k).val.1 < (seq (k + 1)).val.1 ∧
      (seq k).val.2 ⊆ (seq (k + 1)).val.2 ∧
      (∀ w ∈ (seq (k + 1)).val.2, w.length ≤ (seq k).val.1 → w ∈ (seq k).val.2) := by
    obtain ⟨h₁, h₂, -, h₄, -⟩ := (hstep k (seq k)).choose_spec.choose_spec
    exact ⟨h₁, h₂, h₄⟩
  have hbound_mono : StrictMono fun k => (seq k).val.1 :=
    strictMono_nat_of_lt_succ fun k => (hmono k).1
  have hsub (k j : ℕ) (hkj : k ≤ j) : (seq k).val.2 ⊆ (seq j).val.2 := by
    induction j, hkj using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ j _ ih => exact ih.trans (hmono j).2.1
  have hpres (k j : ℕ) (hkj : k ≤ j) (w : List Bool) (hwj : w ∈ (seq j).val.2)
      (hwm : w.length ≤ (seq k).val.1) : w ∈ (seq k).val.2 := by
    induction j, hkj using Nat.le_induction with
    | base => exact hwj
    | succ j hkj ih =>
      exact ih ((hmono j).2.2 w hwj (hwm.trans (hbound_mono.monotone hkj)))
  let B : Set (List Bool) := { w | ∃ k, w ∈ (seq k).val.2 }
  refine ⟨B, fun cand => ?_⟩
  obtain ⟨k, rfl⟩ := he cand
  obtain ⟨-, -, -, -, n, hn⟩ := (hstep k (seq k)).choose_spec.choose_spec
  refine ⟨n, hn B fun w hwm => ?_⟩
  constructor
  · rintro ⟨j, hwj⟩
    rcases le_total j (k + 1) with hjk | hkj
    · exact hsub j (k + 1) hjk hwj
    · exact hpres (k + 1) j hkj w hwj hwm
  · intro hw
    exact ⟨k + 1, hw⟩

end CoNPDiagonal

open Classical CoNPDiagonal in
/-- **Baker–Gill–Solovay `coNP` lower bound**
([Baker, Gill and Solovay, Theorem 3][BakerGillSolovay1975]):
for some oracle language `B`, `unaryLengthLanguage B` does not belong to `coNP` relative to `B`. -/
theorem exists_unaryLengthLanguage_notMem_coNPWithOracle :
    ∃ B : Set (List Bool), unaryLengthLanguage B ∉ coNPWithOracle B encBits := by
  obtain ⟨B, hB⟩ := CoNPDiagonal.exists_oracle
  refine ⟨B, fun ⟨p, V, ⟨program, hcert, hprogram⟩, hV⟩ => ?_⟩
  obtain ⟨k, st, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  obtain ⟨n, hn⟩ := hB ⟨k, st, machine, c, d, p⟩
  apply hn
  have hspec := hV (List.replicate n true)
  simp only [Set.mem_compl_iff, replicate_mem_unaryLengthLanguage, encBits,
    Function.Embedding.refl_apply, List.length_replicate] at hspec
  refine Iff.trans (exists_congr fun w => and_congr_right fun hwl => ?_) hspec.symm
  have hout := hrun (List.replicate n true, w) (languageOracle B)
  have hlen : (encProd encBits encBits (List.replicate n true, w)).length =
      2 * n + 1 + p.eval n := by
    simp only [length_encProd, encBits, Function.Embedding.refl_apply, List.length_replicate,
      hwl, Candidate.certPoly]
  rw [hlen, hprogram (List.replicate n true, w)] at hout
  simp only [Candidate.acceptProg, Candidate.clock, Candidate.certPoly, OracleComp.interpret_map,
    hout]
  change decide (encBool (V (List.replicate n true, w)) = [true]) = true ↔
    V (List.replicate n true, w) = true
  cases V (List.replicate n true, w) <;> rfl

/-- **Baker–Gill–Solovay, Theorem 3** [BakerGillSolovay1975]: relative to some oracle language `B`,
`NP` and `coNP` differ. -/
theorem exists_NPWithOracle_ne_coNPWithOracle :
    ∃ B : Set (List Bool), NPWithOracle B encBits ≠ coNPWithOracle B encBits := by
  obtain ⟨B, hB⟩ := exists_unaryLengthLanguage_notMem_coNPWithOracle
  exact ⟨B, fun h => hB (h ▸ unaryLengthLanguage_mem_NPWithOracle B)⟩

/-- **Baker–Gill–Solovay `coNP` relativization barrier** ([Baker, Gill and Solovay, Theorems 1 and
3][BakerGillSolovay1975]): there is an oracle relative to which `NP = coNP` and another relative to
which `NP ≠ coNP`. -/
theorem baker_gill_solovay_coNP :
    (∃ A : Set (List Bool), NPWithOracle A encBits = coNPWithOracle A encBits) ∧
      ∃ B : Set (List Bool), NPWithOracle B encBits ≠ coNPWithOracle B encBits :=
  ⟨exists_NPWithOracle_eq_coNPWithOracle, exists_NPWithOracle_ne_coNPWithOracle⟩

end Cslib.Complexity
