/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BakerGillSolovay
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Extension
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ExtensionValue
import CslibFrontier.Foundations.BooleanAnalysis.MultiquadraticExtension
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.RingTheory.Trace.Basic

/-!
# Any proof of `P = NP` needs non-algebrizing techniques

Aaronson and Wigderson ([AaronsonWigderson2009], Theorem 5.3) construct an oracle language `A`
and an extension of `A`, of degree at most two in each variable, such that `NP` relative to `A` is
not contained in `P` relative to the extension. The separating language is the unary length
language of `A`, which is in `NP` relative to `A`
(`Cslib.Complexity.unaryLengthLanguage_mem_NPWithOracle`). In the sense of their Definition 2.3,
the inclusion `NP ⊆ P` therefore does not algebrize: it fails when the containing class `P` alone
is given access to an extension of the oracle. So no argument that survives such access proves it.

The extension is accessed through its language under a naming of the finite fields
(`Cslib.Complexity.ExtensionOracle.language`; see
`CslibFrontier.Computability.Complexity.Classes.Oracle.Extension` for the encoding). One oracle and
one extension work for every naming, because the coefficients of the polynomials constructed here
are fixed by every automorphism of their field.

The language answers one bit of a value. The source's machines receive the whole value, and the
separation holds for them too: whole values are obtained from the language in polynomial time
(`CslibFrontier.Computability.Complexity.Classes.Oracle.ExtensionValue`).

## The construction

The oracle and its extension are assembled from one block for each length `n`: a set of accepted
words of length `n` and, for each finite field, a polynomial in `n` variables. The assembly
diagonalizes against the countably many clocked machines
(`Cslib.Complexity.BakerGillSolovay.Candidate`,
`Cslib.Complexity.exists_oracle_diagonal_of_blocks`).
At a length `n` where the square of the clock is below `2 ^ n`, a machine is run on `1ⁿ` with the
block empty. If it accepts, the block stays empty. Otherwise its requests name, over the various
fields, fewer than `2 ^ n` points in `n` variables, even after closing each set of points under the
automorphisms of its field. By Lemma 4.5 of the source
(`Cslib.BitString.exists_card_le_forall_exists_mem_restrictDegree_two`) some point `w` of the cube
can be accepted by polynomials that vanish at all of them; averaging over the automorphisms with an
element of trace one makes their coefficients fixed. The machine receives the same answers and now
rejects a word of the language.

The source enumerates deterministic oracle machines with time bound `n ^ log n`. Here the
machines are those with polynomial clocks, which is what the statement about `P` needs.

## Main results

* `Cslib.Complexity.exists_unaryLengthLanguage_notMem_PWithOracle_extension`: some oracle language
  and extension of it of degree at most two in each variable are such that the unary length language
  of the oracle is not in `P` relative to the extension.
* `Cslib.Complexity.exists_not_NPWithOracle_subset_PWithOracle_extension`: relative to them, `NP`
  with the oracle is not contained in `P` with the extension.
* `Cslib.Complexity.exists_unaryLengthLanguage_notMem_PWithWordOracle_valueOracle`,
  `Cslib.Complexity.exists_not_NPWithOracle_subset_PWithWordOracle_valueOracle`: the same two
  statements when each request receives the whole value at a point.

## References

* [S. Aaronson and A. Wigderson, *Algebrization: a new barrier in complexity theory*]
  [AaronsonWigderson2009], Theorem 5.3 and Lemma 4.5.
-/

public section

open MvPolynomial

namespace Cslib.Complexity

open BitString BakerGillSolovay Turing.MultiTapeTM

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

open Classical in
/-- The part of an oracle and its extension in `n` variables: the accepted words and, for each
finite field, a polynomial with coefficients fixed by the automorphisms of the field. -/
private structure Block (n : ℕ) where
  words : Set (List Bool)
  poly (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] : MvPolynomial (Fin n) (GaloisField p k)
  poly_mem_restrictDegree (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] :
    poly p k ∈ restrictDegree (Fin n) (GaloisField p k) 2
  eval_poly (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] (x : Fin n → Bool) :
    eval (bitPoint x) (poly p k) = bitVal (GaloisField p k) (decide (List.ofFn x ∈ words))
  map_poly (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] (g : GaloisField p k ≃+* GaloisField p k) :
    map (g : GaloisField p k →+* GaloisField p k) (poly p k) = poly p k

/-- The block accepting nothing. -/
private noncomputable def Block.empty (n : ℕ) : Block n where
  words := ∅
  poly _ _ _ _ := 0
  poly_mem_restrictDegree _ _ _ _ := zero_mem _
  eval_poly _ _ _ _ _ := by simp [bitVal]
  map_poly _ _ _ _ _ := map_zero _

/-- The oracle language assembled from blocks. -/
private def oracleSet (b : ∀ n, Block n) : Set (List Bool) := {w | w ∈ (b w.length).words}

/-- The extension oracle assembled from blocks. -/
private noncomputable def extension (b : ∀ n, Block n) : ExtensionOracle (oracleSet b) 2 where
  poly p _ k _ m := (b m).poly p k
  poly_mem_restrictDegree p _ k _ m := (b m).poly_mem_restrictDegree p k
  eval_poly p _ k _ m x := by
    classical
    rw [(b m).eval_poly]
    refine congrArg _ (decide_eq_decide.mpr ?_)
    change _ ↔ List.ofFn x ∈ (b (List.ofFn x).length).words
    rw [List.length_ofFn]

/-- A value of the assembled extension depends only on the block in as many variables as the point
has coordinates. -/
private theorem value_extension {b : ∀ n, Block n} {n : ℕ} {x : Block n} (hb : b n = x)
    (ν : FieldNaming) {c : FiniteFieldCode} {y : List (AdjoinRoot c.f)} (h : y.length = n) :
    (extension b).value ν c y =
      (ν c).symm (eval (fun t => ν c (y.get (t.cast h.symm))) (x.poly c.p c.f.natDegree)) := by
  subst h hb
  rfl

/-- The assembled extension has the same language under all namings. -/
private theorem language_extension_eq (b : ∀ n, Block n) (ν ν' : FieldNaming) :
    (extension b).language ν = (extension b).language ν' := by
  have hvalue (c : FiniteFieldCode) (y : List (AdjoinRoot c.f)) :
      (extension b).value ν c y = (extension b).value ν' c y := by
    apply (ν' c).injective
    set g : GaloisField c.p c.f.natDegree ≃+* GaloisField c.p c.f.natDegree :=
      (ν c).symm.trans (ν' c) with hg
    have h := map_eval (g : GaloisField c.p c.f.natDegree →+* GaloisField c.p c.f.natDegree)
      (fun i => ν c (y.get i)) ((b y.length).poly c.p c.f.natDegree)
    rw [(b y.length).map_poly] at h
    simpa [ExtensionOracle.value, extension, Function.comp_def, hg] using h
  simp only [ExtensionOracle.language, hvalue]

/-- Whether a word is in the language of the assembled extension depends only on the blocks up to
its length. -/
private theorem mem_language_extension_congr {b b' : ∀ n, Block n} (ν : FieldNaming)
    (w : List Bool) (h : ∀ n ≤ w.length, b n = b' n) :
    w ∈ (extension b).language ν ↔ w ∈ (extension b').language ν := by
  refine exists_congr fun e => and_congr_left fun he => ?_
  have hlen : e.point.length ≤ w.length := he ▸ e.length_point_le_length
  have hvalue : (extension b).value ν e.code e.point = (extension b').value ν e.code e.point :=
    value_extension rfl ν rfl |>.trans (value_extension (h _ hlen).symm ν rfl).symm
  change _ = true ↔ _ = true
  rw [hvalue]

/-- Over a finite Galois extension `L` of `K`, let a polynomial of degree at most `d` in each
variable extend a Boolean function and vanish on a set of points closed under the automorphisms.
Then such a polynomial exists with coefficients fixed by the automorphisms: sum the conjugates of
its multiple by an element of trace one. -/
private theorem exists_forall_map_eq_self {σ K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {d : ℕ} {P : MvPolynomial σ L}
    (hP : P ∈ restrictDegree σ L d) (f : (σ → Bool) → Bool)
    (hf : ∀ x, eval (bitPoint x) P = bitVal L (f x)) (Y : Set (σ → L))
    (hY : ∀ g : Gal(L/K), ∀ y ∈ Y, g ∘ y ∈ Y) (hvanish : ∀ y ∈ Y, eval y P = 0) :
    ∃ u ∈ restrictDegree σ L d, (∀ x, eval (bitPoint x) u = bitVal L (f x)) ∧
      (∀ y ∈ Y, eval y u = 0) ∧ ∀ g : Gal(L/K), map (g : L →+* L) u = u := by
  classical
  obtain ⟨a, ha⟩ := Algebra.trace_surjective K L 1
  have hsum : ∑ g : Gal(L/K), g a = 1 := by
    rw [← trace_eq_sum_automorphisms, ha, map_one]
  -- the value of a conjugate at a point is the conjugate of the value at the conjugate point
  have hconj (g : Gal(L/K)) (y : σ → L) :
      eval y (map (g : L →+* L) (C a * P)) = g (a * eval (g.symm ∘ y) P) := by
    have h := map_eval (g : L →+* L) (g.symm ∘ y) (C a * P)
    rw [show (g : L →+* L) ∘ (g.symm ∘ y) = y from funext fun t => g.apply_symm_apply _,
      map_mul (eval _), eval_C] at h
    exact h.symm
  refine ⟨∑ g : Gal(L/K), map (g : L →+* L) (C a * P), sum_mem fun g _ => ?_, fun x => ?_,
    fun y hy => ?_, fun h => ?_⟩
  · have haP : C a * P ∈ restrictDegree σ L d := by
      rw [C_mul']
      exact Submodule.smul_mem _ _ hP
    rw [mem_restrictDegree] at haP ⊢
    exact fun s hs => haP s (support_map_subset _ _ hs)
  · have hbit (g : Gal(L/K)) : g.symm ∘ bitPoint x = (bitPoint x : σ → L) := by
      funext t
      simp [bitVal, apply_ite g.symm]
    simp_rw [map_sum, hconj, hbit, hf, map_mul]
    simp [bitVal, apply_ite, hsum]
  · simp_rw [map_sum, hconj]
    exact Finset.sum_eq_zero fun g _ => by rw [hvanish _ (hY g.symm y hy), mul_zero, map_zero]
  · rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    rw [map_map]
    rfl

/-- The order of the field of a query: its characteristic and degree. -/
private abbrev order (e : ExtensionQuery) : Nat.Primes × ℕ+ :=
  (⟨e.code.p, e.code.prime.out⟩, ⟨e.code.f.natDegree, e.code.irreducible.natDegree_pos⟩)

/-- **The points asked about.** For finitely many words of length at most `ℓ`, there are sets of
points in `n` variables over the fields of the various orders, closed under the automorphisms, of
total size at most `ℓ` times the number of words, which contain the point of every query in `n`
variables among the words. -/
private theorem exists_query_points (ν : FieldNaming) (n ℓ : ℕ) (Q : Finset (List Bool))
    (hQ : ∀ v ∈ Q, v.length ≤ ℓ) :
    ∃ Y : ∀ i : Nat.Primes × ℕ+, Finset (Fin n → GaloisField i.1 i.2),
      (∀ s : Finset (Nat.Primes × ℕ+), ∑ i ∈ s, (Y i).card ≤ Q.card * ℓ) ∧
      (∀ (i : Nat.Primes × ℕ+) (g : Gal(GaloisField i.1 i.2 / ZMod i.1))
        (y : Fin n → GaloisField i.1 i.2), y ∈ Y i → (fun t => g (y t)) ∈ Y i) ∧
      ∀ e : ExtensionQuery, encExtensionQuery e ∈ Q → ∀ h : e.point.length = n,
        (fun t => ν e.code (e.point.get (t.cast h.symm))) ∈ Y (order e) := by
  classical
  have hfin : (encExtensionQuery ⁻¹' (Q : Set (List Bool))).Finite :=
    Q.finite_toSet.preimage encExtensionQuery.injective.injOn
  -- the images of the point of a query under the automorphisms of its field
  let orbit (e : ExtensionQuery) : Finset (Σ i : Nat.Primes × ℕ+, Fin n → GaloisField i.1 i.2) :=
    if h : e.point.length = n then
      Finset.univ.image fun g : Gal(GaloisField (order e).1 (order e).2 / ZMod (order e).1) =>
        ⟨order e, fun t => g (ν e.code (e.point.get (t.cast h.symm)))⟩
    else ∅
  let S := hfin.toFinset.biUnion orbit
  refine ⟨fun i => S.preimage
    (Sigma.mk (β := fun i : Nat.Primes × ℕ+ => Fin n → GaloisField i.1 i.2) i)
    sigma_mk_injective.injOn, fun s => ?_, fun i g y hy => ?_, fun e he h => ?_⟩
  · have horbit : ∀ e ∈ hfin.toFinset, (orbit e).card ≤ ℓ := fun e he => by
      simp only [orbit]
      split
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
          GaloisField.finrank _ (order e).2.ne_zero]
        exact e.natDegree_le_length.trans (hQ _ (hfin.mem_toFinset.mp he))
      · simp
    have hqueries : hfin.toFinset.card ≤ Q.card := Finset.card_le_card_of_injOn encExtensionQuery
      (fun e he => hfin.mem_toFinset.mp he) encExtensionQuery.injective.injOn
    rw [← Finset.card_sigma]
    calc _ ≤ S.card := Finset.card_le_card fun z hz =>
          Finset.mem_preimage.mp (Finset.mem_sigma.mp hz).2
      _ ≤ hfin.toFinset.card * ℓ := Finset.card_biUnion_le_card_mul _ _ _ horbit
      _ ≤ Q.card * ℓ := Nat.mul_le_mul_right ℓ hqueries
  · obtain ⟨e, he, hy⟩ := Finset.mem_biUnion.mp (Finset.mem_preimage.mp hy)
    refine Finset.mem_preimage.mpr (Finset.mem_biUnion.mpr ⟨e, he, ?_⟩)
    by_cases h : e.point.length = n
    · simp only [orbit, dite_eq_left h, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨g', hg'⟩ := hy
      cases hg'
      exact ⟨g * g', rfl⟩
    · simp [orbit, h] at hy
  · refine Finset.mem_preimage.mpr (Finset.mem_biUnion.mpr ⟨e, hfin.mem_toFinset.mpr he, ?_⟩)
    simp only [orbit, dite_eq_left h]
    exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩

/-- **The block that defeats a run.** Given finitely many words of length at most `ℓ` whose number
times `ℓ` is below `2 ^ n`, there is a block accepting some word of length `n` whose polynomials
vanish at the point of every query in `n` variables among the words. -/
private theorem exists_block (ν : FieldNaming) (n ℓ : ℕ) (Q : Finset (List Bool))
    (hQ : ∀ v ∈ Q, v.length ≤ ℓ) (hcard : Q.card * ℓ < 2 ^ n) :
    ∃ x : Block n, (∃ w ∈ x.words, w.length = n) ∧
      ∀ e : ExtensionQuery, encExtensionQuery e ∈ Q → ∀ h : e.point.length = n,
        eval (fun t => ν e.code (e.point.get (t.cast h.symm)))
          (x.poly e.code.p e.code.f.natDegree) = 0 := by
  classical
  obtain ⟨Y, hY, hclosed, hmem⟩ := exists_query_points ν n ℓ Q hQ
  -- Lemma 4.5, starting from the zero polynomials, which extend the zero function
  obtain ⟨B, hB, h45⟩ := exists_card_le_forall_exists_mem_restrictDegree_two
    (F := fun i : Nat.Primes × ℕ+ => GaloisField i.1 i.2) (fun _ : Fin n → Bool => false)
    (fun _ => 0) (fun _ => zero_mem _) (fun _ _ => by simp [bitVal]) Y _ hY
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := Finset.univ)
    (by simpa using hB.trans_lt hcard)
  obtain ⟨P, hP⟩ := h45 (fun x => decide (x = w)) fun x hx =>
    decide_eq_false fun h : x = w => hw (h ▸ hx)
  choose u hdeg hcube hvanish hfix using fun i => exists_forall_map_eq_self
    (K := ZMod i.1) (hP i).1 _ (hP i).2.1 (Y i) (hclosed i)
    fun y hy => ((hP i).2.2 y hy).trans (map_zero _)
  refine ⟨{
      words := {List.ofFn w}
      poly := fun p _ k _ => u (⟨p, Fact.out⟩, ⟨k, NeZero.pos k⟩)
      poly_mem_restrictDegree := fun p _ k _ => hdeg (⟨p, Fact.out⟩, ⟨k, NeZero.pos k⟩)
      eval_poly := fun p _ k _ x =>
        (hcube (⟨p, Fact.out⟩, ⟨k, NeZero.pos k⟩) x).trans <| congrArg (bitVal _) <|
          decide_eq_decide.mpr <| by simp [List.ofFn_inj]
      map_poly := fun p _ k _ g => hfix (⟨p, Fact.out⟩, ⟨k, NeZero.pos k⟩)
        (AlgEquiv.ofRingEquiv (R := ZMod p) (A₁ := GaloisField p k) (A₂ := GaloisField p k)
          (f := g) fun a => RingHom.congr_fun
            (Subsingleton.elim (g.toRingHom.comp (algebraMap _ _)) (algebraMap _ _)) a) },
    ⟨_, rfl, List.length_ofFn⟩, fun e he h => hvanish (order e) _ (hmem e he h)⟩

/-- **The adversary against a candidate.** At a length where the square of the clock is below
`2 ^ n`, an empty block can be replaced without changing the answers to the candidate's requests,
by a block on which the answer of the candidate on `1ⁿ` is wrong. -/
private theorem exists_block_defeating (ν : FieldNaming) (candidate : Candidate) (n : ℕ)
    (hn : candidate.clock n * candidate.clock n < 2 ^ n) (b : ∀ n, Block n)
    (hb : b n = Block.empty n) :
    ∃ x : Block n,
      (∀ q ∈ OracleComp.queriesWith (languageOracle ((extension b).language ν))
          ((fun w => decide (w = [true])) <$> candidate.output n),
        q.2 ∈ (extension (Function.update b n x)).language ν ↔ q.2 ∈ (extension b).language ν) ∧
      ¬(OracleComp.interpret (m := Id) (languageOracle ((extension b).language ν))
          ((fun w => decide (w = [true])) <$> candidate.output n) = true ↔
        ∃ w ∈ x.words, w.length = n) := by
  classical
  simp only [OracleComp.queriesWith_map]
  by_cases hacc : OracleComp.interpret (m := Id) (languageOracle ((extension b).language ν))
      ((fun w => decide (w = [true])) <$> candidate.output n) = true
  · refine ⟨Block.empty n, fun q _ => ?_, by simp [hacc, Block.empty]⟩
    rw [← hb, Function.update_eq_self]
  set Q := OracleComp.queriesWith (languageOracle ((extension b).language ν)) (candidate.output n)
    with hQ
  have hcard : (Q.map Prod.snd).toFinset.card ≤ candidate.clock n :=
    (List.toFinset_card_le _).trans <| by
      rw [List.length_map]
      exact candidate.length_queriesWith_output_le n _
  obtain ⟨x, hx, hzero⟩ := exists_block ν n (candidate.clock n) (Q.map Prod.snd).toFinset
    (fun v hv => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact candidate.length_le_of_mem_queriesWith_output n _ q hq)
    ((Nat.mul_le_mul_right _ hcard).trans_lt hn)
  refine ⟨x, fun q hq => exists_congr fun e => and_congr_left fun he => ?_,
    fun h => hacc (h.mpr hx)⟩
  have hvalue : (extension (Function.update b n x)).value ν e.code e.point =
      (extension b).value ν e.code e.point := by
    by_cases h : e.point.length = n
    · rw [value_extension (Function.update_self ..) ν h, value_extension hb ν h,
        hzero e (List.mem_toFinset.mpr (he ▸ List.mem_map_of_mem hq)) h]
      simp [Block.empty]
    · exact (value_extension (Function.update_of_ne h x b) ν rfl).trans
        (value_extension rfl ν rfl).symm
  change _ = true ↔ _ = true
  rw [hvalue]

/-- **Aaronson–Wigderson, Theorem 5.3, with its separating language** [AaronsonWigderson2009]:
there are an oracle language `A` and an extension oracle `E` of `A`, of degree at most two in each
variable, such that under every naming of the finite fields the unary length language of `A` is not
decidable in polynomial time relative to the language of `E`. -/
theorem exists_unaryLengthLanguage_notMem_PWithOracle_extension :
    ∃ (A : Set (List Bool)) (E : ExtensionOracle A 2),
      ∀ ν : FieldNaming, unaryLengthLanguage A ∉ PWithOracle (E.language ν) encBits := by
  obtain ⟨ν₀⟩ : Nonempty FieldNaming := inferInstance
  obtain ⟨b, hb⟩ := exists_oracle_diagonal_of_blocks (Block := Block) Block.empty
    (fun b => (extension b).language ν₀) (fun _ _ w h => mem_language_extension_congr ν₀ w h)
    (fun (c : Candidate) n => (fun w => decide (w = [true])) <$> c.output n)
    (fun n x => ∃ w ∈ x.words, w.length = n) fun c =>
      (PolynomiallyBounded.eventually_lt_two_pow (f := fun n => c.clock n * c.clock n)
        (by unfold Candidate.clock; fun_prop)).mono fun n hn b hbn =>
          exists_block_defeating ν₀ c n hn b hbn
  refine ⟨oracleSet b, extension b, fun ν hP => ?_⟩
  rw [language_extension_eq b ν ν₀] at hP
  obtain ⟨f, hf, hdecides⟩ := hP
  obtain ⟨c, hc⟩ := Candidate.exists_interpret_output_eq hf
  obtain ⟨n, hn⟩ := hb c
  apply hn
  rw [OracleComp.interpret_map, hc n]
  change decide (encBool (f (List.replicate n true)) = [true]) = true ↔ _
  have hwords : (∃ w ∈ oracleSet b, w.length = n) ↔ ∃ w ∈ (b n).words, w.length = n :=
    exists_congr fun w => and_congr_left fun h => h ▸ Iff.rfl
  rw [← hwords, ← replicate_mem_unaryLengthLanguage, hdecides]
  simp [encBool]

/-- **Aaronson–Wigderson, Theorem 5.3** [AaronsonWigderson2009]: there are an oracle language `A`
and an extension oracle `E` of `A`, of degree at most two in each variable, such that under every
naming of the finite fields `NP` relative to `A` is not contained in `P` relative to the language
of `E`. So the inclusion `NP ⊆ P` does not algebrize. -/
theorem exists_not_NPWithOracle_subset_PWithOracle_extension :
    ∃ (A : Set (List Bool)) (E : ExtensionOracle A 2),
      ∀ ν : FieldNaming, ¬NPWithOracle A encBits ⊆ PWithOracle (E.language ν) encBits := by
  obtain ⟨A, E, h⟩ := exists_unaryLengthLanguage_notMem_PWithOracle_extension
  exact ⟨A, E, fun ν hsub => h ν (hsub (unaryLengthLanguage_mem_NPWithOracle A))⟩

/-- **The separating language, with whole values** [AaronsonWigderson2009]: there are an oracle
language `A` and an extension oracle `E` of `A`, of degree at most two in each variable, such that
under every naming of the finite fields the unary length language of `A` is not decided in
polynomial time even when each request receives the whole value of the extension at a point
(`Cslib.Complexity.ExtensionOracle.valueOracle`). -/
theorem exists_unaryLengthLanguage_notMem_PWithWordOracle_valueOracle :
    ∃ (A : Set (List Bool)) (E : ExtensionOracle A 2),
      ∀ ν : FieldNaming, unaryLengthLanguage A ∉ PWithWordOracle (E.valueOracle ν) encBits := by
  obtain ⟨A, E, h⟩ := exists_unaryLengthLanguage_notMem_PWithOracle_extension
  exact ⟨A, E, fun ν hP => h ν (E.PWithWordOracle_valueOracle_subset ν encBits hP)⟩

/-- **Aaronson–Wigderson, Theorem 5.3, with whole values** [AaronsonWigderson2009]: there are an
oracle language `A` and an extension oracle `E` of `A`, of degree at most two in each variable,
such that under every naming of the finite fields `NP` relative to `A` is not contained in
polynomial time with the whole values of the extension. -/
theorem exists_not_NPWithOracle_subset_PWithWordOracle_valueOracle :
    ∃ (A : Set (List Bool)) (E : ExtensionOracle A 2),
      ∀ ν : FieldNaming, ¬NPWithOracle A encBits ⊆ PWithWordOracle (E.valueOracle ν) encBits := by
  obtain ⟨A, E, h⟩ := exists_unaryLengthLanguage_notMem_PWithWordOracle_valueOracle
  exact ⟨A, E, fun ν hsub => h ν (hsub (unaryLengthLanguage_mem_NPWithOracle A))⟩

end Cslib.Complexity
