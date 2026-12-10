/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Oracle.Selection
public import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform.Bridge
public import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform.ExpClass
import CslibFrontier.Computability.Complexity.Classes.Oracle.Algebrization
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Foundations.BooleanAnalysis.MultiquadraticExtension

/-!
# Collapse of `NEXP`, `EXP`, and `E` into `P/poly` under algebrization

We directly formalize the polynomial-size `NEXP^{Ã} ⊆ P^A/poly` consequence on p. 27 following
Theorem 5.6 (Section 5.3, pp. 26–27) of [Aaronson and Wigderson][AaronsonWigderson2009] (adapting
the monotone witness-locking technique of [Heller][Heller1984] via Lemma 4.5): there exist a
Boolean oracle `A : Language Bool` and a multiquadratic extension oracle `E : ExtensionOracle A 2`
such that under every naming `ν : FieldNaming` of the finite fields, every language in
`NEXPWithOracle (E.language ν) encBits` (and hence, as immediate corollaries, every language in
`EXPWithOracle (E.language ν) encBits` and `EWithOracle (E.language ν) encBits`) belongs to
`PPolyOracle A` and to `PPolyOracle (E.language ν)`. The sharper linear-size
`NTIME^{Ã}(2^n) ⊂ SIZE^A(n)` statement of Theorem 5.6 (p. 26) itself is not formalized here; our
single-query-layer circuit witness uses polynomially bounded query arity (`PolynomiallyBounded s`).

## Proof overview

1. We maintain automorphism-invariant polynomials (`map g (E.poly p k m) = E.poly p k m`), so that
   `E.language ν` is independent of the field naming `ν`. Fixing one `ν₀ : FieldNaming` then
   suffices for all namings simultaneously.
2. Each `(idx, n)` pair (`cand = enum idx`, input length `n`) is scheduled at the polynomially
   bounded stage `M = stageOf enum idx n`, where the verifier's clock on `(x, w)` is `≤ 2 ^ M`.
3. In Step `M.1`, we fold over all `≤ (M + 1) ^ 2 * 2 ^ M` pairs `((idx, n), x)` at stage `M`,
   locking an accepting admissible extension `(A', E')` together with its `≤ 2 ^ M` valid field
   queries (each of field degree `≤ 2 ^ M`) whenever one exists, while keeping arities
   `< codeArity M = (7 * M + 10) + M` frozen. Across stages `0..M`, the total Galois-orbit size of
   all locked queries is at most `(M + 1) ^ 3 * 2 ^ (3 * M) ≤ 2 ^ (6 * M + 3)`.
4. In Step `M.2`, Lemma 4.5 (`Cslib.BitString.exists_card_le_forall_exists_mem_restrictDegree_two`)
   at arity `m_M = (7 * M + 10) + M` produces a bad subset `Bad` of size `≤ 2 ^ (6 * M + 3)`,
   leaving more than `(M + 1) ^ 2` disjoint `2 ^ M`-word blocks `{z ++ u | u ∈ {0, 1}^M}` disjoint
   from `Bad`. Assigning a distinct clean prefix `z_{idx, n}` to each task at stage `M` writes the
   locked truth table at `z_{idx, n} ++ padBitsToM x` and averages the patched polynomials over the
   Galois group with an element of trace one to preserve automorphism invariance and every locked
   field evaluation.
5. A 3-gate `oracleSignature` circuit `(queryLayer src).comp (constLayer n)` of fan-in
   `max m_M 2 = poly(n)` then reads `L.slice n` from `A` in one query.

## Main results

* `Cslib.Complexity.exists_NEXPWithOracle_extension_singleQuery_circuits`: single-query-layer
  polynomial-fan-in circuit witness underlying the `NEXP^{Ã} ⊆ P^A/poly` collapse.
* `Cslib.Complexity.exists_NEXPWithOracle_extension_subset_PPolyOracle`: the polynomial-size
  `NEXP^{Ã} ⊆ P^A/poly` consequence on p. 27 following AW09 Theorem 5.6 (Section 5.3, pp. 26–27);
  `EXPWithOracle_subset_NEXPWithOracle` and `EWithOracle_subset_EXPWithOracle` immediately
  specialize it to `EXP` and `E`.

## References

* [S. Aaronson, A. Wigderson, *Algebrization: A New Barrier in Complexity
  Theory*][AaronsonWigderson2009]
* [H. Heller, *On Relativized Polynomial and Exponential Computations*][Heller1984]
-/

public section

namespace Cslib.Complexity

open BitString Circuits Circuits.Boolean Probability _root_.Turing _root_.Turing.MultiTapeTM
  MvPolynomial

section HellerCollapse

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Order `(p, k)` of a finite field `GaloisField p k`. -/
private abbrev FieldOrder : Type := Nat.Primes × ℕ+

private abbrev mkFieldOrder (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] : FieldOrder :=
  ((⟨p, Fact.out⟩ : Nat.Primes), (⟨k, NeZero.pos k⟩ : ℕ+))

/-- Automorphism invariance of an extension oracle: every polynomial has coefficients fixed by the
automorphisms of its field, making `E.language ν` independent of the field naming `ν`. -/
private def AutInvariant {W : Set (List Bool)} (E : ExtensionOracle W 2) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] (m : ℕ)
    (g : GaloisField p k ≃+* GaloisField p k),
    map (g : GaloisField p k →+* GaloisField p k) (E.poly p k m) = E.poly p k m

/-- An automorphism-invariant extension oracle has the same language under every field naming. -/
private theorem language_eq_of_autInvariant {W : Set (List Bool)} {E : ExtensionOracle W 2}
    (hinv : AutInvariant E) (ν ν' : FieldNaming) :
    E.language ν = E.language ν' := by
  have hval (c : FiniteFieldCode) (y : List (AdjoinRoot c.f)) :
      E.value ν c y = E.value ν' c y := by
    apply (ν' c).injective
    set g : GaloisField c.p c.f.natDegree ≃+* GaloisField c.p c.f.natDegree :=
      (ν c).symm.trans (ν' c) with hg
    have h := map_eval (g : GaloisField c.p c.f.natDegree →+* GaloisField c.p c.f.natDegree)
      (fun i => ν c (y.get i)) (E.poly c.p c.f.natDegree y.length)
    rw [hinv c.p c.f.natDegree y.length g] at h
    simpa [ExtensionOracle.value, Function.comp_def, hg] using h
  simp only [ExtensionOracle.language, hval]

/-- Countable representation of `NEXP^O` verifier candidates `(machine, c, d, p)`. -/
private structure NEXPCandidate where
  km : ℕ
  st : ℕ
  machine : MultiTapePTM km Bool (Fin st) Unit
  c : ℕ
  d : ℕ
  p : Polynomial ℕ

private instance instCountablePolynomialNat : Countable (Polynomial ℕ) := by
  refine Function.Injective.countable
    (f := fun p : Polynomial ℕ => (List.range (p.natDegree + 1)).map p.coeff) fun p₁ p₂ heq => ?_
  have hdeg : p₁.natDegree = p₂.natDegree := by
    have hlen := congrArg List.length heq
    simp only [List.length_map, List.length_range] at hlen
    omega
  ext j
  by_cases hj : j ≤ p₁.natDegree
  · have hget := congrArg (fun l => l[j]?) heq
    simp only [List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hj),
      List.getElem?_range (Nat.lt_succ_of_le (hdeg ▸ hj)), Option.map_some,
      Option.some.injEq] at hget
    exact hget
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hj),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ not_le.mp hj)]

private instance instCountableNEXPCandidate : Countable NEXPCandidate :=
  Function.Injective.countable
    (f := fun cand : NEXPCandidate =>
      (⟨cand.km, cand.st, (cand.machine, cand.c, cand.d, cand.p)⟩ :
        Σ km st : ℕ, MultiTapePTM km Bool (Fin st) Unit × ℕ × ℕ × Polynomial ℕ))
    fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by
      cases h
      rfl

/-- Stage assignment for candidate `idx` and input length `n`: polynomially bounded in `n` for each
fixed `idx`, while bounding `idx`, `n`, and `log₂` of the verifier clock on `(x, w)`. -/
private def stageOf (enum : ℕ → NEXPCandidate) (idx n : ℕ) : ℕ :=
  let cand := enum idx
  idx + n + cand.c + cand.d * (n + cand.p.eval n + 3)

private theorem idx_le_stageOf (enum : ℕ → NEXPCandidate) (idx n : ℕ) :
    idx ≤ stageOf enum idx n := by
  dsimp only [stageOf]
  omega

private theorem n_le_stageOf (enum : ℕ → NEXPCandidate) (idx n : ℕ) :
    n ≤ stageOf enum idx n := by
  dsimp only [stageOf]
  omega

private theorem polynomiallyBounded_stageOf (enum : ℕ → NEXPCandidate) (idx : ℕ) :
    PolynomiallyBounded (stageOf enum idx) := by
  rcases h : enum idx with ⟨km, st, machine, c, d, p⟩
  have heq : stageOf enum idx = fun n => idx + n + c + d * (n + p.eval n + 3) := by
    funext n
    unfold stageOf
    rw [h]
  rw [heq]
  fun_prop

/-- Clock fuel of `cand` on `(x, w)`. -/
private def candFuel (cand : NEXPCandidate) (x w : List Bool) : ℕ :=
  cand.c * ((encProd encBits encBits (x, w)).length + 1) ^ cand.d

private theorem candFuel_le_two_pow_stageOf (enum : ℕ → NEXPCandidate) (idx : ℕ)
    (x w : List Bool) (hw : w.length = 2 ^ (enum idx).p.eval x.length) :
    candFuel (enum idx) x w ≤ 2 ^ stageOf enum idx x.length := by
  rcases h : enum idx with ⟨km, st, machine, c, d, p⟩
  rw [h] at hw
  unfold candFuel stageOf
  rw [h]
  simp only [length_encProd, encBits_apply, hw]
  set n := x.length
  have h1 : 2 * n + 2 ≤ 2 ^ (n + p.eval n + 2) := by
    calc 2 * n + 2 = 2 * (n + 1) := by ring
      _ ≤ 2 * 2 ^ (n + 1) := Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le
      _ = 2 ^ (n + 2) := (pow_succ' 2 (n + 1)).symm
      _ ≤ 2 ^ (n + p.eval n + 2) := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : 2 ^ p.eval n ≤ 2 ^ (n + p.eval n + 2) :=
    Nat.pow_le_pow_right two_pos (by omega)
  have hbase : 2 * n + 1 + 2 ^ p.eval n + 1 ≤ 2 ^ (n + p.eval n + 3) := by
    calc 2 * n + 1 + 2 ^ p.eval n + 1
        = (2 * n + 2) + 2 ^ p.eval n := by ring
      _ ≤ 2 ^ (n + p.eval n + 2) + 2 ^ (n + p.eval n + 2) := Nat.add_le_add h1 h2
      _ = 2 * 2 ^ (n + p.eval n + 2) := (two_mul _).symm
      _ = 2 ^ (n + p.eval n + 3) := (pow_succ' 2 (n + p.eval n + 2)).symm
  have hc : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  calc c * (2 * n + 1 + 2 ^ p.eval n + 1) ^ d
      ≤ 2 ^ c * (2 ^ (n + p.eval n + 3)) ^ d :=
        Nat.mul_le_mul hc (Nat.pow_le_pow_left hbase d)
    _ = 2 ^ (c + d * (n + p.eval n + 3)) := by
        rw [← pow_mul, mul_comm (n + p.eval n + 3) d, ← pow_add]
    _ ≤ 2 ^ (idx + n + c + d * (n + p.eval n + 3)) := Nat.pow_le_pow_right two_pos (by omega)

/-- Whether candidate `cand` accepts `x` under oracle language `O`. -/
private def AcceptsCand (cand : NEXPCandidate) (O : Set (List Bool)) (x : List Bool) : Prop :=
  let ⟨_, _, machine, c, d, p⟩ := cand
  ∃ w : List Bool, w.length = 2 ^ p.eval x.length ∧
    ((machine.answerStep (languageOracle O))^[
      c * ((encProd encBits encBits (x, w)).length + 1) ^ d]
      (MultiTapeMachine.FiniteConfig.init machine.initial
        (encProd encBits encBits (x, w)))).tapes.output.headD false = true

/-- Locked field-evaluation constraint `(arity, order, point, value)` across any arity. -/
private structure LockedEval where
  arity : ℕ
  order : FieldOrder
  point : Fin arity → GaloisField order.1 order.2
  value : GaloisField order.1 order.2

/-- Total Galois-orbit weight of a list of locked evaluations. -/
private def lockedWeight (locked : List LockedEval) : ℕ :=
  (locked.map fun lc => lc.order.2.val).sum

private theorem lockedWeight_append (l₁ l₂ : List LockedEval) :
    lockedWeight (l₁ ++ l₂) = lockedWeight l₁ + lockedWeight l₂ := by
  simp only [lockedWeight, List.map_append, List.sum_append]

private def SatisfiesLocked (locked : List LockedEval) {W : Set (List Bool)}
    (E : ExtensionOracle W 2) : Prop :=
  ∀ lc ∈ locked, eval lc.point (E.poly lc.order.1 lc.order.2 lc.arity) = lc.value

/-- Field-evaluation constraint locked by an `ExtensionQuery` `q` against `E` under naming `ν₀`. -/
private noncomputable def queryLock (ν₀ : FieldNaming) {W : Set (List Bool)}
    (E : ExtensionOracle W 2) (q : ExtensionQuery) : LockedEval :=
  let i : FieldOrder := mkFieldOrder q.code.p q.code.f.natDegree
  let pt : Fin q.point.length → GaloisField i.1 i.2 := fun j => ν₀ q.code (q.point.get j)
  ⟨q.point.length, i, pt, eval pt (E.poly i.1 i.2 q.point.length)⟩

private theorem value_eq_of_satisfies_queryLock (ν₀ : FieldNaming) {W₁ W₂ : Set (List Bool)}
    (E : ExtensionOracle W₁ 2) (E' : ExtensionOracle W₂ 2) (q : ExtensionQuery)
    (h : eval (queryLock ν₀ E q).point
        (E'.poly (queryLock ν₀ E q).order.1 (queryLock ν₀ E q).order.2
          (queryLock ν₀ E q).arity) = (queryLock ν₀ E q).value) :
    E'.value ν₀ q.code q.point = E.value ν₀ q.code q.point := by
  dsimp only [queryLock, mkFieldOrder] at h
  change (ν₀ q.code).symm _ = (ν₀ q.code).symm _
  exact congrArg (ν₀ q.code).symm h

open Classical in
/-- Trace all valid field evaluations made during `rem` deterministic instructions of `machine`
against `E.language ν₀`, recording `queryLock ν₀ E q` for each valid query `q`. -/
private noncomputable def traceAllValidQueries {km st : ℕ}
    (machine : MultiTapePTM km Bool (Fin st) Unit)
    (ν₀ : FieldNaming) {W : Set (List Bool)} (E : ExtensionOracle W 2) :
    (rem : ℕ) → MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit → List LockedEval
  | 0, _ => []
  | rem + 1, cfg =>
    let nextCfg := machine.answerStep (languageOracle (E.language ν₀)) cfg
    let rest := traceAllValidQueries machine ν₀ E rem nextCfg
    if (machine.pendingQuery cfg).isSome then
      Function.extend encExtensionQuery (fun q => queryLock ν₀ E q :: rest)
        (fun _ => rest) (machine.pendingRequest cfg)
    else rest

private theorem lockedWeight_traceAllValidQueries_le {km st : ℕ}
    (machine : MultiTapePTM km Bool (Fin st) Unit)
    (ν₀ : FieldNaming) {W : Set (List Bool)} (E : ExtensionOracle W 2) :
    ∀ (rem inputSize steps : ℕ) (cfg : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit),
      MultiTapeMachine.FiniteConfig.SpaceBound inputSize steps 1 cfg →
      lockedWeight (traceAllValidQueries machine ν₀ E rem cfg) ≤ rem * (steps + rem)
  | 0, _, _, _, _ => by simp [traceAllValidQueries, lockedWeight]
  | rem + 1, inputSize, steps, cfg, hsp => by
    classical
    unfold traceAllValidQueries
    dsimp only
    have hsp' : MultiTapeMachine.FiniteConfig.SpaceBound inputSize (steps + 1) 1
        (machine.answerStep (languageOracle (E.language ν₀)) cfg) := by
      have hlo : languageOracle (E.language ν₀) =
          fun q : Unit × List Bool => [decide (q.2 ∈ E.language ν₀)] :=
        funext fun q => languageOracle_apply (E.language ν₀) q
      rw [hlo]
      exact machine.spaceBound_answerStep (fun u => decide (u ∈ E.language ν₀)) hsp
    have ih := lockedWeight_traceAllValidQueries_le machine ν₀ E rem inputSize (steps + 1) _ hsp'
    have hstep_eq : steps + 1 + rem = steps + (rem + 1) := by omega
    rw [hstep_eq] at ih
    split_ifs with hq
    · by_cases hex : ∃ q : ExtensionQuery, encExtensionQuery q = machine.pendingRequest cfg
      · rcases hex with ⟨q, hqu⟩
        rw [← hqu, encExtensionQuery.injective.extend_apply]
        simp only [lockedWeight, queryLock, mkFieldOrder, List.map_cons, List.sum_cons]
        have hdeg : q.code.f.natDegree ≤ steps :=
          calc q.code.f.natDegree
              ≤ (encExtensionQuery q).length := q.natDegree_le_length
            _ = (machine.pendingRequest cfg).length := congrArg List.length hqu
            _ ≤ steps := machine.length_pendingRequest_le hsp
        calc q.code.f.natDegree +
              lockedWeight (traceAllValidQueries machine ν₀ E rem _)
            ≤ (steps + (rem + 1)) + rem * (steps + (rem + 1)) := Nat.add_le_add (by omega) ih
          _ = (rem + 1) * (steps + (rem + 1)) := by ring
      · rw [Function.extend_apply' _ _ _ hex]
        exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

private theorem satisfiesLocked_traceAllValidQueries {km st : ℕ}
    (machine : MultiTapePTM km Bool (Fin st) Unit)
    (ν₀ : FieldNaming) {W : Set (List Bool)} (E : ExtensionOracle W 2) :
    ∀ (rem : ℕ) (cfg : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit),
      SatisfiesLocked (traceAllValidQueries machine ν₀ E rem cfg) E
  | 0, _, _, h => nomatch h
  | rem + 1, cfg, lc, hlc => by
    unfold traceAllValidQueries at hlc
    dsimp only at hlc
    have ih := satisfiesLocked_traceAllValidQueries machine ν₀ E rem
      (machine.answerStep (languageOracle (E.language ν₀)) cfg)
    split_ifs at hlc with hq
    · by_cases hex : ∃ q : ExtensionQuery, encExtensionQuery q = machine.pendingRequest cfg
      · rcases hex with ⟨q, hqu⟩
        rw [← hqu, encExtensionQuery.injective.extend_apply] at hlc
        rcases List.mem_cons.mp hlc with rfl | hmem
        · rfl
        · exact ih lc hmem
      · rw [Function.extend_apply' _ _ _ hex] at hlc
        exact ih lc hlc
    · exact ih lc hlc

open Classical in
/-- Any extension `E'` satisfying `traceAllValidQueries machine ν₀ E rem cfg` executes the exact
same `rem` deterministic steps from `cfg` as `E` under naming `ν₀`. -/
private theorem iterate_eq_of_satisfies_traceAllValidQueries {km st : ℕ}
    (machine : MultiTapePTM km Bool (Fin st) Unit) (ν₀ : FieldNaming)
    {W₁ W₂ : Set (List Bool)} (E : ExtensionOracle W₁ 2) (E' : ExtensionOracle W₂ 2) :
    ∀ (rem : ℕ) (cfg : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit),
      SatisfiesLocked (traceAllValidQueries machine ν₀ E rem cfg) E' →
      (machine.answerStep (languageOracle (E'.language ν₀)))^[rem] cfg =
        (machine.answerStep (languageOracle (E.language ν₀)))^[rem] cfg
  | 0, _, _ => rfl
  | rem + 1, cfg, hsat => by
    have hstep : machine.answerStep (languageOracle (E'.language ν₀)) cfg =
        machine.answerStep (languageOracle (E.language ν₀)) cfg := by
      have hans {W : Set (List Bool)} (E₀ : ExtensionOracle W 2) :
          machine.answerStep (languageOracle (E₀.language ν₀)) cfg =
            if (machine.pendingQuery cfg).isSome then
              machine.receiveBit (cfg, decide (machine.pendingRequest cfg ∈ E₀.language ν₀))
            else machine.localStep cfg :=
        machine.answerStep_bit (fun u => decide (u ∈ E₀.language ν₀)) cfg
      rw [hans E', hans E]
      by_cases hq : (machine.pendingQuery cfg).isSome = true
      · simp only [hq, ↓reduceIte]
        congr 2
        by_cases hex : ∃ q : ExtensionQuery, encExtensionQuery q = machine.pendingRequest cfg
        · rcases hex with ⟨q, hqu⟩
          have hmem : queryLock ν₀ E q ∈
              traceAllValidQueries machine ν₀ E (rem + 1) cfg := by
            unfold traceAllValidQueries
            dsimp only
            rw [ite_eq_left hq, ← hqu, encExtensionQuery.injective.extend_apply]
            exact List.mem_cons_self
          have hval : E'.value ν₀ q.code q.point = E.value ν₀ q.code q.point :=
            value_eq_of_satisfies_queryLock ν₀ E E' q (hsat _ hmem)
          rw [← hqu]
          apply decide_eq_decide.mpr
          simp only [ExtensionOracle.language, encExtensionQuery.injective.mem_set_image,
            Set.mem_ofPred_eq, hval]
        · have hnot : ∀ {W : Set (List Bool)} (E₀ : ExtensionOracle W 2),
              machine.pendingRequest cfg ∉ E₀.language ν₀ := by
            rintro W E₀ ⟨q', -, hq'u⟩
            exact hex ⟨q', hq'u⟩
          simp [hnot E', hnot E]
      · rw [Bool.not_eq_true] at hq
        simp [hq]
    have htail : SatisfiesLocked
        (traceAllValidQueries machine ν₀ E rem
          (machine.answerStep (languageOracle (E.language ν₀)) cfg)) E' := by
      intro lc hlc
      apply hsat lc
      unfold traceAllValidQueries
      dsimp only
      split_ifs with hq
      · by_cases hex : ∃ q : ExtensionQuery, encExtensionQuery q = machine.pendingRequest cfg
        · rcases hex with ⟨q, hqu⟩
          rw [← hqu, encExtensionQuery.injective.extend_apply]
          exact List.mem_cons_of_mem _ hlc
        · rw [Function.extend_apply' _ _ _ hex]
          exact hlc
      · exact hlc
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep]
    exact iterate_eq_of_satisfies_traceAllValidQueries machine ν₀ E E' rem _ htail

/-- Coding arity `8 * M + 10 = (7 * M + 10) + M` for stage `M`. -/
private abbrev codeArity (M : ℕ) : ℕ := (7 * M + 10) + M

/-- Cumulative upper bound on locked Galois-orbit weight at the start of stage `M`. -/
private def lockedBudget : ℕ → ℕ
  | 0 => 0
  | M + 1 => lockedBudget M + (M + 1) ^ 2 * 2 ^ (3 * M)

private theorem lockedBudget_succ_le_two_pow (M : ℕ) :
    lockedBudget (M + 1) ≤ 2 ^ (6 * M + 3) := by
  have hcube : ∀ k : ℕ, lockedBudget (k + 1) ≤ (k + 1) ^ 3 * 2 ^ (3 * k) := by
    intro k
    induction k with
    | zero => simp [lockedBudget]
    | succ k ih =>
      rw [lockedBudget]
      have hpow : 2 ^ (3 * k) ≤ 2 ^ (3 * (k + 1)) := Nat.pow_le_pow_right two_pos (by omega)
      have hpoly : (k + 1) ^ 3 + (k + 2) ^ 2 ≤ (k + 2) ^ 3 := by
        calc (k + 1) ^ 3 + (k + 2) ^ 2
            ≤ (k + 1) ^ 3 + (k + 2) ^ 2 + (2 * k ^ 2 + 5 * k + 3) := Nat.le_add_right _ _
          _ = (k + 2) ^ 3 := by ring
      calc lockedBudget (k + 1) + (k + 2) ^ 2 * 2 ^ (3 * (k + 1))
          ≤ (k + 1) ^ 3 * 2 ^ (3 * k) + (k + 2) ^ 2 * 2 ^ (3 * (k + 1)) :=
            Nat.add_le_add_right ih _
        _ ≤ (k + 1) ^ 3 * 2 ^ (3 * (k + 1)) + (k + 2) ^ 2 * 2 ^ (3 * (k + 1)) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow) _
        _ = ((k + 1) ^ 3 + (k + 2) ^ 2) * 2 ^ (3 * (k + 1)) := by ring
        _ ≤ (k + 2) ^ 3 * 2 ^ (3 * (k + 1)) := Nat.mul_le_mul_right _ hpoly
  have hm_pow : (M + 1) ^ 3 ≤ 2 ^ (3 * M + 3) := by
    calc (M + 1) ^ 3 ≤ (2 ^ (M + 1)) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
      _ = 2 ^ (3 * M + 3) := by
        rw [← pow_mul]
        congr 1
        ring
  calc lockedBudget (M + 1)
      ≤ (M + 1) ^ 3 * 2 ^ (3 * M) := hcube M
    _ ≤ 2 ^ (3 * M + 3) * 2 ^ (3 * M) := Nat.mul_le_mul_right _ hm_pow
    _ = 2 ^ (6 * M + 3) := by
      rw [← pow_add]
      congr 1
      ring

/-- An extension `(A', E')` is admissible relative to `(L₀, words₀, E₀, locked₀)` when `E'` is
automorphism-invariant, agrees with `(words₀, E₀)` strictly below `L₀`, and satisfies `locked₀`. -/
private def AdmissibleExt (L₀ : ℕ) (words₀ : Set (List Bool)) (E₀ : ExtensionOracle words₀ 2)
    (locked₀ : List LockedEval) (A' : Set (List Bool)) (E' : ExtensionOracle A' 2) : Prop :=
  AutInvariant E' ∧
  (∀ w : List Bool, w.length < L₀ → (w ∈ A' ↔ w ∈ words₀)) ∧
  (∀ (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] (m : ℕ),
    m < L₀ → E'.poly p k m = E₀.poly p k m) ∧
  SatisfiesLocked locked₀ E'

private theorem AdmissibleExt.refl (L₀ : ℕ) (words₀ : Set (List Bool))
    (E₀ : ExtensionOracle words₀ 2) (locked₀ : List LockedEval)
    (hinv : AutInvariant E₀) (hlock : SatisfiesLocked locked₀ E₀) :
    AdmissibleExt L₀ words₀ E₀ locked₀ words₀ E₀ :=
  ⟨hinv, fun _ _ => Iff.rfl, fun _ _ _ _ _ _ => rfl, hlock⟩

private theorem AdmissibleExt.trans {L₀ L₁ : ℕ} {W₀ W₁ W₂ : Set (List Bool)}
    {E₀ : ExtensionOracle W₀ 2} {E₁ : ExtensionOracle W₁ 2} {E₂ : ExtensionOracle W₂ 2}
    {lk₀ lk₁ : List LockedEval} (hL : L₀ ≤ L₁) (hlk : ∀ lc ∈ lk₀, lc ∈ lk₁)
    (h01 : AdmissibleExt L₀ W₀ E₀ lk₀ W₁ E₁) (h12 : AdmissibleExt L₁ W₁ E₁ lk₁ W₂ E₂) :
    AdmissibleExt L₀ W₀ E₀ lk₀ W₂ E₂ :=
  ⟨h12.1,
    fun w hw => (h12.2.1 w (lt_of_lt_of_le hw hL)).trans (h01.2.1 w hw),
    fun p _ k _ m hm => (h12.2.2.1 p k m (lt_of_lt_of_le hm hL)).trans (h01.2.2.1 p k m hm),
    fun lc hlc => h12.2.2.2 lc (hlk lc hlc)⟩

/-- State maintained across Heller locking and multiquadratic coding stages. -/
private structure HellerBundle where
  words : Set (List Bool)
  ext : ExtensionOracle words 2
  aut_inv : AutInvariant ext
  locked : List LockedEval
  sat_locked : SatisfiesLocked locked ext

/-- Lock one task-input query `(cand, x)` at stage `M` (`candFuel ≤ 2 ^ M`), freezing acceptance or
rejection across all extensions admissible relative to the returned `HellerBundle`. -/
private theorem lock_single_input (ν₀ : FieldNaming) (L₀ M : ℕ) (cand : NEXPCandidate)
    (x : List Bool)
    (hfuel_le : ∀ w : List Bool, w.length = 2 ^ cand.p.eval x.length →
      candFuel cand x w ≤ 2 ^ M)
    (cur : HellerBundle) :
    ∃ next : HellerBundle,
      AdmissibleExt L₀ cur.words cur.ext cur.locked next.words next.ext ∧
      (∀ lc ∈ cur.locked, lc ∈ next.locked) ∧
      lockedWeight next.locked ≤ lockedWeight cur.locked + 2 ^ (2 * M) ∧
      ∀ (A'' : Set (List Bool)) (E'' : ExtensionOracle A'' 2),
        AdmissibleExt L₀ next.words next.ext next.locked A'' E'' →
        (AcceptsCand cand (E''.language ν₀) x ↔ AcceptsCand cand (next.ext.language ν₀) x) := by
  classical
  by_cases hex : ∃ (A' : Set (List Bool)) (E' : ExtensionOracle A' 2),
      AdmissibleExt L₀ cur.words cur.ext cur.locked A' E' ∧
      AcceptsCand cand (E'.language ν₀) x
  · obtain ⟨A', E', hadm, hacc⟩ := hex
    rcases cand with ⟨km, st, machine, c, d, p⟩
    obtain ⟨w, hw_len, hw_acc⟩ := hacc
    set fuel := c * ((encProd encBits encBits (x, w)).length + 1) ^ d
    set cfg₀ := MultiTapeMachine.FiniteConfig.init machine.initial (encProd encBits encBits (x, w))
    set newLocks := traceAllValidQueries machine ν₀ E' fuel cfg₀
    have hfuel_bound : fuel ≤ 2 ^ M := hfuel_le w hw_len
    have hnew_weight : lockedWeight newLocks ≤ 2 ^ (2 * M) := by
      have hsp₀ : MultiTapeMachine.FiniteConfig.SpaceBound
          (encProd encBits encBits (x, w)).length 0 1 cfg₀ :=
        MultiTapeMachine.FiniteConfig.spaceBound_init machine.initial _ 1
      calc lockedWeight newLocks
          ≤ fuel * (0 + fuel) :=
            lockedWeight_traceAllValidQueries_le machine ν₀ E' fuel _ 0 cfg₀ hsp₀
        _ = fuel * fuel := by rw [zero_add]
        _ ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul hfuel_bound hfuel_bound
        _ = 2 ^ (2 * M) := by rw [← pow_add, two_mul]
    have hnew_sat : SatisfiesLocked newLocks E' :=
      satisfiesLocked_traceAllValidQueries machine ν₀ E' fuel cfg₀
    let next : HellerBundle :=
      { words := A'
        ext := E'
        aut_inv := hadm.1
        locked := cur.locked ++ newLocks
        sat_locked := fun lc hlc => by
          rcases List.mem_append.mp hlc with h₁ | h₂
          · exact hadm.2.2.2 lc h₁
          · exact hnew_sat lc h₂ }
    have hnext_acc : AcceptsCand ⟨km, st, machine, c, d, p⟩ (next.ext.language ν₀) x :=
      ⟨w, hw_len, hw_acc⟩
    refine ⟨next, hadm, fun lc hlc => List.mem_append_left _ hlc,
      by
        rw [show next.locked = cur.locked ++ newLocks from rfl, lockedWeight_append]
        omega,
      fun A'' E'' hadm'' => ?_⟩
    have hrun := iterate_eq_of_satisfies_traceAllValidQueries machine ν₀ E' E'' fuel cfg₀
      fun lc hlc => hadm''.2.2.2 lc (List.mem_append_right _ hlc)
    have hA''_acc : AcceptsCand ⟨km, st, machine, c, d, p⟩ (E''.language ν₀) x :=
      ⟨w, hw_len, by
        dsimp only [cfg₀, fuel] at hrun
        rw [hrun]
        exact hw_acc⟩
    exact iff_of_true hA''_acc hnext_acc
  · refine ⟨cur, AdmissibleExt.refl L₀ cur.words cur.ext cur.locked cur.aut_inv cur.sat_locked,
      fun _ h => h, Nat.le_add_right _ _, fun A'' E'' hadm'' => ?_⟩
    have hnot_A'' : ¬AcceptsCand cand (E''.language ν₀) x := fun hacc =>
      hex ⟨A'', E'', hadm'', hacc⟩
    have hnot_cur : ¬AcceptsCand cand (cur.ext.language ν₀) x := fun hacc =>
      hex ⟨cur.words, cur.ext,
        AdmissibleExt.refl L₀ cur.words cur.ext cur.locked cur.aut_inv cur.sat_locked, hacc⟩
    exact iff_of_false hnot_A'' hnot_cur

/-- Fold `lock_single_input` across an arbitrary list of `(cand, x)` pairs at stage `M`. -/
private theorem lock_list (ν₀ : FieldNaming) (L₀ M : ℕ)
    (items : List {cx : NEXPCandidate × List Bool //
      ∀ w : List Bool, w.length = 2 ^ cx.1.p.eval cx.2.length →
        candFuel cx.1 cx.2 w ≤ 2 ^ M})
    (cur : HellerBundle) :
    ∃ next : HellerBundle,
      AdmissibleExt L₀ cur.words cur.ext cur.locked next.words next.ext ∧
      (∀ lc ∈ cur.locked, lc ∈ next.locked) ∧
      lockedWeight next.locked ≤ lockedWeight cur.locked + items.length * 2 ^ (2 * M) ∧
      ∀ item ∈ items, ∀ (A'' : Set (List Bool)) (E'' : ExtensionOracle A'' 2),
        AdmissibleExt L₀ next.words next.ext next.locked A'' E'' →
        (AcceptsCand item.val.1 (E''.language ν₀) item.val.2 ↔
          AcceptsCand item.val.1 (next.ext.language ν₀) item.val.2) := by
  induction items generalizing cur with
  | nil =>
    exact ⟨cur, AdmissibleExt.refl L₀ cur.words cur.ext cur.locked cur.aut_inv cur.sat_locked,
      fun _ h => h, by simp, fun _ h => nomatch h⟩
  | cons head tail ih =>
    obtain ⟨mid, hadm₁, hsub₁, hwt₁, hlock₁⟩ :=
      lock_single_input ν₀ L₀ M head.val.1 head.val.2 head.property cur
    obtain ⟨fin, hadm₂, hsub₂, hwt₂, hlock₂⟩ := ih mid
    refine ⟨fin, hadm₁.trans le_rfl hsub₁ hadm₂, fun lc hlc => hsub₂ lc (hsub₁ lc hlc),
      by
        simp only [List.length_cons]
        nlinarith,
      fun item hitem A'' E'' hadm'' => ?_⟩
    rcases List.mem_cons.mp hitem with rfl | hmem
    · have hmid_fin := hlock₁ fin.words fin.ext hadm₂
      have hmid_A'' := hlock₁ A'' E'' (hadm₂.trans le_rfl hsub₂ hadm'')
      exact hmid_A''.trans hmid_fin.symm
    · exact hlock₂ item hmem A'' E'' hadm''

/-- Union of Galois orbits of all arity-`L₀` locked query points. -/
private noncomputable def orbitUnion (L₀ : ℕ) :
    List LockedEval → Finset (Σ i : FieldOrder, Fin L₀ → GaloisField i.1 i.2)
  | [] => ∅
  | lc :: rest => by
    classical
    exact (if h : lc.arity = L₀ then
      Finset.univ.image fun g : Gal(GaloisField lc.order.1 lc.order.2 / ZMod lc.order.1) =>
        ⟨lc.order, fun j => g (lc.point (j.cast h.symm))⟩
    else ∅) ∪ orbitUnion L₀ rest

private theorem card_orbitUnion_le (L₀ : ℕ) (locked : List LockedEval) :
    (orbitUnion L₀ locked).card ≤ lockedWeight locked := by
  classical
  induction locked with
  | nil => simp [orbitUnion, lockedWeight]
  | cons lc rest ih =>
    unfold orbitUnion
    simp only [lockedWeight, List.map_cons, List.sum_cons]
    have hhead : (if h : lc.arity = L₀ then
        Finset.univ.image fun g : Gal(GaloisField lc.order.1 lc.order.2 / ZMod lc.order.1) =>
          (⟨lc.order, fun j => g (lc.point (j.cast h.symm))⟩ :
            Σ i : FieldOrder, Fin L₀ → GaloisField i.1 i.2)
      else ∅).card ≤ lc.order.2.val := by
      split_ifs with h
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
          GaloisField.finrank _ lc.order.2.ne_zero]
      · exact Nat.zero_le _
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hhead ih)

private theorem mem_orbitUnion_iff (L₀ : ℕ) (locked : List LockedEval)
    (p : Σ i : FieldOrder, Fin L₀ → GaloisField i.1 i.2) :
    p ∈ orbitUnion L₀ locked ↔
      ∃ lc ∈ locked, ∃ h : lc.arity = L₀,
        ∃ g : Gal(GaloisField lc.order.1 lc.order.2 / ZMod lc.order.1),
          (⟨lc.order, fun j => g (lc.point (j.cast h.symm))⟩ :
            Σ i : FieldOrder, Fin L₀ → GaloisField i.1 i.2) = p := by
  classical
  induction locked with
  | nil => simp [orbitUnion]
  | cons lc rest ih =>
    unfold orbitUnion
    rw [Finset.mem_union, ih]
    constructor
    · rintro (hhead | ⟨lc', hlc', h, g, hp⟩)
      · split_ifs at hhead with h
        · obtain ⟨g, -, hp⟩ := Finset.mem_image.mp hhead
          exact ⟨lc, List.mem_cons_self, h, g, hp⟩
        · exact (Finset.notMem_empty _ hhead).elim
      · exact ⟨lc', List.mem_cons_of_mem _ hlc', h, g, hp⟩
    · rintro ⟨lc', hlc', h, g, hp⟩
      rcases List.mem_cons.mp hlc' with rfl | hmem
      · left
        rw [dite_eq_left h]
        exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, hp⟩
      · right
        exact ⟨lc', hmem, h, g, hp⟩

/-- Tasks `(idx, n)` scheduled at stage `M`. -/
private def StageTask (enum : ℕ → NEXPCandidate) (M : ℕ) : Type :=
  {pair : Fin (M + 1) × Fin (M + 1) // stageOf enum pair.1.val pair.2.val = M}

private noncomputable instance instFintypeStageTask (enum : ℕ → NEXPCandidate) (M : ℕ) :
    Fintype (StageTask enum M) := by
  classical exact Subtype.fintype _

/-- Pad `x : Fin n → Bool` with trailing `false` bits to `Fin M → Bool`. -/
private def padBitsToM {n M : ℕ} (x : Fin n → Bool) (j : Fin M) : Bool :=
  if hj : j.val < n then x ⟨j.val, hj⟩ else false

/-- Package a patched arity-`L₀` Boolean slice `f'` and automorphism-invariant multiquadratic
extension `p'` into a new `HellerBundle` agreeing with `mid` below `L₀` and satisfying
`mid.locked`. Keeping `f'` and `p'` as parameters prevents `whnf` from unfolding stage-coding
witnesses during proof checking. -/
private theorem exists_coded_bundle (L₀ : ℕ) (mid : HellerBundle)
    (f' : (Fin L₀ → Bool) → Bool)
    (p' : ∀ i : FieldOrder, MvPolynomial (Fin L₀) (GaloisField i.1 i.2))
    (hp'_deg : ∀ i, p' i ∈ restrictDegree (Fin L₀) (GaloisField i.1 i.2) 2)
    (hp'_ext : ∀ i (z : Fin L₀ → Bool),
      eval (bitPoint z) (p' i) = bitVal (GaloisField i.1 i.2) (f' z))
    (hp'_inv : ∀ (i : FieldOrder) (g : GaloisField i.1 i.2 ≃+* GaloisField i.1 i.2),
      map (g : GaloisField i.1 i.2 →+* GaloisField i.1 i.2) (p' i) = p' i)
    (hp'_locked : ∀ lc ∈ mid.locked, ∀ h : lc.arity = L₀,
      eval (fun j => lc.point (j.cast h.symm)) (p' lc.order) = lc.value) :
    ∃ next : HellerBundle,
      next.locked = mid.locked ∧
      AdmissibleExt L₀ mid.words mid.ext mid.locked next.words next.ext ∧
      (∀ z : Fin L₀ → Bool, List.ofFn z ∈ next.words ↔ f' z = true) := by
  classical
  let words₂ : Set (List Bool) :=
    {u | if hu : u.length = L₀ then
        f' (fun i : Fin L₀ => u[i.val]'(i.isLt.trans_eq hu.symm)) = true
      else u ∈ mid.words}
  have hofFn_mem_words₂ : ∀ z : Fin L₀ → Bool, List.ofFn z ∈ words₂ ↔ f' z = true := by
    intro z
    have hlen : (List.ofFn z).length = L₀ := List.length_ofFn
    simp only [words₂, Set.mem_ofPred_eq, hlen, ↓reduceDIte]
    have heq_z : (fun i : Fin L₀ => (List.ofFn z)[i.val]'(i.isLt.trans_eq hlen.symm)) = z := by
      funext i
      simp
    rw [heq_z]
  let ext₂ : ExtensionOracle words₂ 2 :=
    { poly := fun p _ k _ m₀ =>
        if hm : m₀ = L₀ then hm ▸ p' (mkFieldOrder p k) else mid.ext.poly p k m₀
      poly_mem_restrictDegree := fun p _ k _ m₀ => by
        by_cases hm : m₀ = L₀
        · subst m₀
          simp only [↓reduceDIte]
          exact hp'_deg (mkFieldOrder p k)
        · simp only [hm, ↓reduceDIte]
          exact mid.ext.poly_mem_restrictDegree p k m₀
      eval_poly := fun p _ k _ m₀ z => by
        by_cases hm : m₀ = L₀
        · subst m₀
          simp only [↓reduceDIte]
          refine (hp'_ext (mkFieldOrder p k) z).trans (congrArg (bitVal (GaloisField p k)) ?_)
          cases hf : f' z <;> simp [hofFn_mem_words₂, hf]
        · simp only [hm, ↓reduceDIte]
          rw [mid.ext.eval_poly p k m₀ z]
          have hmem : List.ofFn z ∈ words₂ ↔ List.ofFn z ∈ mid.words := by
            simp only [words₂, Set.mem_ofPred_eq, List.length_ofFn, hm, ↓reduceDIte]
          exact congrArg (bitVal (GaloisField p k)) (decide_eq_decide.mpr hmem.symm) }
  have hinv₂ : AutInvariant ext₂ := fun p _ k _ m₀ g => by
    by_cases hm : m₀ = L₀
    · subst m₀
      dsimp only [ext₂]
      simp only [↓reduceDIte]
      exact hp'_inv (mkFieldOrder p k) g
    · dsimp only [ext₂]
      simp only [hm, ↓reduceDIte]
      exact mid.aut_inv p k m₀ g
  have hsat₂ : SatisfiesLocked mid.locked ext₂ := by
    rintro ⟨arity, order, point, value⟩ hlc
    change eval point (ext₂.poly order.1 order.2 arity) = value
    by_cases hm : arity = L₀
    · subst arity
      dsimp only [ext₂]
      simp only [↓reduceDIte]
      exact hp'_locked ⟨L₀, order, point, value⟩ hlc rfl
    · dsimp only [ext₂]
      simp only [hm, ↓reduceDIte]
      exact mid.sat_locked ⟨arity, order, point, value⟩ hlc
  refine ⟨⟨words₂, ext₂, hinv₂, mid.locked, hsat₂⟩, rfl, ?_, hofFn_mem_words₂⟩
  exact ⟨hinv₂,
    fun u hu => by
      have hne : u.length ≠ L₀ := Nat.ne_of_lt hu
      simp only [words₂, Set.mem_ofPred_eq, hne, ↓reduceDIte],
    fun _ _ _ _ m₀ hm₀ => dite_eq_right (Nat.ne_of_lt hm₀),
    hsat₂⟩

open Classical in
/-- Lemma 4.5 + Galois averaging at arity `L₀`: there is a small bad set `Bad` of cube points
(`Bad.card ≤ lockedWeight mid.locked`) such that any Boolean function `f'` agreeing with `mid.words`
on `Bad` can be realized at arity `L₀` by an admissible automorphism-invariant bundle extending
`mid`. -/
private theorem exists_galois_patched_bundle (L₀ : ℕ) (mid : HellerBundle) :
    ∃ Bad : Finset (Fin L₀ → Bool), Bad.card ≤ lockedWeight mid.locked ∧
      ∀ f' : (Fin L₀ → Bool) → Bool,
        (∀ w ∈ Bad, f' w = decide (List.ofFn w ∈ mid.words)) →
        ∃ next : HellerBundle,
          next.locked = mid.locked ∧
          AdmissibleExt L₀ mid.words mid.ext mid.locked next.words next.ext ∧
          ∀ z : Fin L₀ → Bool, List.ofFn z ∈ next.words ↔ f' z = true := by
  classical
  let S := orbitUnion L₀ mid.locked
  let Y (i : FieldOrder) : Finset (Fin L₀ → GaloisField i.1 i.2) :=
    S.preimage (Sigma.mk (β := fun j : FieldOrder => Fin L₀ → GaloisField j.1 j.2) i)
      sigma_mk_injective.injOn
  have hY_sum : ∀ s : Finset FieldOrder,
      ∑ i ∈ s, (Y i).card ≤ lockedWeight mid.locked := fun s => by
    rw [← Finset.card_sigma]
    calc (s.sigma Y).card
        ≤ S.card := Finset.card_le_card fun z hz =>
          Finset.mem_preimage.mp (Finset.mem_sigma.mp hz).2
      _ ≤ lockedWeight mid.locked := card_orbitUnion_le L₀ mid.locked
  have hY_closed : ∀ (i : FieldOrder) (g : Gal(GaloisField i.1 i.2 / ZMod i.1))
      (y : Fin L₀ → GaloisField i.1 i.2), y ∈ Y i → g ∘ y ∈ Y i := by
    intro i g y hy
    obtain ⟨lc, hlc, h, g', hpg⟩ := (mem_orbitUnion_iff L₀ mid.locked ⟨i, y⟩).mp
      (Finset.mem_preimage.mp hy)
    cases hpg
    exact Finset.mem_preimage.mpr ((mem_orbitUnion_iff L₀ mid.locked _).mpr
      ⟨lc, hlc, h, g * g', rfl⟩)
  have hY_mem : ∀ lc ∈ mid.locked, ∀ h : lc.arity = L₀,
      (fun j => lc.point (j.cast h.symm)) ∈ Y lc.order := fun lc hlc h =>
    Finset.mem_preimage.mpr ((mem_orbitUnion_iff L₀ mid.locked _).mpr ⟨lc, hlc, h, 1, rfl⟩)
  obtain ⟨Bad, hBad_le, hpatch⟩ := exists_card_le_forall_exists_mem_restrictDegree_two
    (F := fun i : FieldOrder => GaloisField i.1 i.2) (fun z => decide (List.ofFn z ∈ mid.words))
    (fun i => mid.ext.poly i.1 i.2 L₀)
    (fun i => mid.ext.poly_mem_restrictDegree i.1 i.2 L₀)
    (fun i z => mid.ext.eval_poly i.1 i.2 L₀ z)
    Y (lockedWeight mid.locked) hY_sum
  refine ⟨Bad, hBad_le, fun f' hf'_bad => ?_⟩
  obtain ⟨P, hP⟩ := hpatch f' hf'_bad
  choose p' hp'_deg hp'_ext hp'_agree hp'_fix using fun i : FieldOrder =>
    exists_forall_map_eq_self (K := ZMod i.1) (hP i).1 f' (hP i).2.1 (Y i : Set _)
      (fun g y hy => hY_closed i g y hy)
      (fun g => mid.aut_inv i.1 i.2 L₀ g.toRingEquiv)
      (fun y hy => (hP i).2.2 y hy)
  have hp'_inv : ∀ (i : FieldOrder) (g : GaloisField i.1 i.2 ≃+* GaloisField i.1 i.2),
      map (g : GaloisField i.1 i.2 →+* GaloisField i.1 i.2) (p' i) = p' i :=
    fun i g => hp'_fix i
      (AlgEquiv.ofCommutes (R := ZMod i.1) (A₁ := GaloisField i.1 i.2)
        (A₂ := GaloisField i.1 i.2) (e := g) fun a => RingHom.congr_fun
          (Subsingleton.elim (g.toRingHom.comp (algebraMap _ _)) (algebraMap _ _)) a)
  exact exists_coded_bundle L₀ mid f' p' hp'_deg hp'_ext hp'_inv fun lc hlc hm => by
    have hev := hp'_agree lc.order (fun j => lc.point (j.cast hm.symm)) (hY_mem lc hlc hm)
    rcases lc with ⟨arity, order, point, value⟩
    dsimp only at hm hev ⊢
    subst hm
    exact hev.trans (mid.sat_locked ⟨arity, order, point, value⟩ hlc)

/-- Clean-prefix assignment for stage `M`: given a bad set of at most `2 ^ (6 * M + 3)` words of
length `codeArity M`, embeds every `StageTask enum M` into a prefix whose entire `2 ^ M`-word block
avoids `Bad`. -/
private theorem exists_clean_prefix_embedding (enum : ℕ → NEXPCandidate) (M : ℕ)
    (Bad : Finset (Fin (codeArity M) → Bool)) (hBad : Bad.card ≤ 2 ^ (6 * M + 3)) :
    ∃ prefAssign : StageTask enum M ↪ Fin (7 * M + 10) → Bool,
      ∀ (t : StageTask enum M) (w : Fin (codeArity M) → Bool),
        w ∈ Bad → prefAssign t ≠ fun i => w (Fin.castAdd M i) := by
  classical
  let projPref (w : Fin ((7 * M + 10) + M) → Bool) : Fin (7 * M + 10) → Bool :=
    fun i => w (Fin.castAdd M i)
  set BadPrefs : Finset (Fin (7 * M + 10) → Bool) := Bad.image projPref
  set CleanPrefs : Finset (Fin (7 * M + 10) → Bool) := Finset.univ \ BadPrefs
  have hcard_tasks : Fintype.card (StageTask enum M) ≤ (M + 1) ^ 2 :=
    (Fintype.card_subtype_le _).trans (by simp [sq])
  have htasks_le_clean : Fintype.card (StageTask enum M) ≤ Fintype.card CleanPrefs := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ BadPrefs),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hbp : BadPrefs.card ≤ 2 ^ (6 * M + 3) := Finset.card_image_le.trans hBad
    have hts : Fintype.card (StageTask enum M) ≤ 2 ^ (6 * M + 3) :=
      calc Fintype.card (StageTask enum M)
          ≤ (M + 1) ^ 2 := hcard_tasks
        _ ≤ (2 ^ (M + 1)) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
        _ = 2 ^ (2 * M + 2) := by
          rw [← pow_mul]
          congr 1
          ring
        _ ≤ 2 ^ (6 * M + 3) := Nat.pow_le_pow_right two_pos (by omega)
    have hbig : 2 * 2 ^ (6 * M + 3) ≤ 2 ^ (7 * M + 10) :=
      (pow_succ' 2 (6 * M + 3)).symm.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    omega
  let e : StageTask enum M ↪ CleanPrefs :=
    (Fintype.equivFin (StageTask enum M)).toEmbedding.trans
      ((Fin.castLEEmb htasks_le_clean).trans (Fintype.equivFin CleanPrefs).symm.toEmbedding)
  refine ⟨e.trans (Function.Embedding.subtype _), fun t w hw ht => ?_⟩
  change (e t).val = projPref w at ht
  exact (Finset.mem_sdiff.mp (e t).property).2 (ht ▸ Finset.mem_image_of_mem projPref hw)

/-- One complete stage `M`: Step `M.1` witness locking + Step `M.2` automorphism-invariant
multiquadratic coding at `codeArity M`. -/
private theorem heller_coding_stage (ν₀ : FieldNaming) (enum : ℕ → NEXPCandidate) (M : ℕ)
    (cur : HellerBundle) (hcur_wt : lockedWeight cur.locked ≤ lockedBudget M) :
    ∃ next : HellerBundle,
      lockedWeight next.locked ≤ lockedBudget (M + 1) ∧
      AdmissibleExt (codeArity M) cur.words cur.ext cur.locked next.words next.ext ∧
      (∀ lc ∈ cur.locked, lc ∈ next.locked) ∧
      ∀ t : StageTask enum M,
        ∃ z_prefix : Fin (7 * M + 10) → Bool,
          ∀ (A'' : Language Bool) (E'' : ExtensionOracle A'' 2),
            AdmissibleExt (codeArity (M + 1)) next.words next.ext next.locked A'' E'' →
            ∀ x : Fin t.val.2.val → Bool,
              (AcceptsCand (enum t.val.1.val) (E''.language ν₀) (List.ofFn x) ↔
                A''.slice (codeArity M)
                  (Fin.append z_prefix (padBitsToM x)) = true) := by
  classical
  set L₀ := codeArity M
  let QueryItem := Σ t : StageTask enum M, Fin t.val.2.val → Bool
  have hcard_tasks : Fintype.card (StageTask enum M) ≤ (M + 1) ^ 2 :=
    (Fintype.card_subtype_le _).trans (by simp [sq])
  have hcard_items : Fintype.card QueryItem ≤ (M + 1) ^ 2 * 2 ^ M := by
    dsimp only [QueryItem]
    rw [Fintype.card_sigma]
    calc (∑ t : StageTask enum M, Fintype.card (Fin t.val.2.val → Bool))
        ≤ ∑ _t : StageTask enum M, 2 ^ M := Finset.sum_le_sum fun t _ => by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          exact Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ t.val.2.isLt)
      _ = Fintype.card (StageTask enum M) * 2 ^ M := by simp
      _ ≤ (M + 1) ^ 2 * 2 ^ M := Nat.mul_le_mul_right _ hcard_tasks
  let toCX (q : QueryItem) :
      {cx : NEXPCandidate × List Bool //
        ∀ w : List Bool, w.length = 2 ^ cx.1.p.eval cx.2.length →
          candFuel cx.1 cx.2 w ≤ 2 ^ M} :=
    ⟨(enum q.1.val.1.val, List.ofFn q.2), fun w hw => by
      have h1 := candFuel_le_two_pow_stageOf enum q.1.val.1.val (List.ofFn q.2) w hw
      simpa only [List.length_ofFn, q.1.property] using h1⟩
  let itemList := (Finset.univ : Finset QueryItem).toList.map toCX
  have hitemList_len : itemList.length ≤ (M + 1) ^ 2 * 2 ^ M := by
    simpa only [itemList, List.length_map, Finset.length_toList, Finset.card_univ] using hcard_items
  obtain ⟨mid, hadm_mid, hsub_mid, hwt_mid, hlock_mid⟩ := lock_list ν₀ L₀ M itemList cur
  have hmid_budget : lockedWeight mid.locked ≤ lockedBudget (M + 1) := by
    rw [lockedBudget]
    have hmul : itemList.length * 2 ^ (2 * M) ≤ (M + 1) ^ 2 * 2 ^ (3 * M) :=
      calc itemList.length * 2 ^ (2 * M)
          ≤ ((M + 1) ^ 2 * 2 ^ M) * 2 ^ (2 * M) := Nat.mul_le_mul_right _ hitemList_len
        _ = (M + 1) ^ 2 * 2 ^ (3 * M) := by
          rw [mul_assoc, ← pow_add]
          congr 2
          omega
    omega
  obtain ⟨Bad, hBad_le, hpatch_bundle⟩ := exists_galois_patched_bundle L₀ mid
  obtain ⟨prefAssign, hpref_clean⟩ := exists_clean_prefix_embedding enum M Bad
    (hBad_le.trans (hmid_budget.trans (lockedBudget_succ_le_two_pow M)))
  let projPref (w : Fin ((7 * M + 10) + M) → Bool) : Fin (7 * M + 10) → Bool :=
    fun i => w (Fin.castAdd M i)
  let f' (w : Fin ((7 * M + 10) + M) → Bool) : Bool :=
    if hex : ∃ t : StageTask enum M, prefAssign t = projPref w then
      let t := hex.choose
      let x : Fin t.val.2.val → Bool := fun i =>
        w (Fin.natAdd (7 * M + 10) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ t.val.2.isLt)⟩)
      decide (AcceptsCand (enum t.val.1.val) (mid.ext.language ν₀) (List.ofFn x))
    else decide (List.ofFn w ∈ mid.words)
  obtain ⟨next, hnext_lk, hadm_mid_next, hofFn_mem_words₂⟩ := hpatch_bundle f' fun w hw =>
    dite_eq_right (by
      rintro ⟨t, ht⟩
      exact hpref_clean t w hw ht)
  refine ⟨next, (congrArg lockedWeight hnext_lk).trans_le hmid_budget,
    hadm_mid.trans le_rfl hsub_mid hadm_mid_next,
    fun lc hlc => hnext_lk ▸ hsub_mid lc hlc,
    fun t => ⟨prefAssign t, fun A'' E'' hadm_A'' x => ?_⟩⟩
  have hadm_mid_A'' : AdmissibleExt L₀ mid.words mid.ext mid.locked A'' E'' :=
    hadm_mid_next.trans
      (by
        dsimp only [L₀, codeArity]
        omega)
      (fun lc hlc => hnext_lk ▸ hlc) hadm_A''
  have hiff_lock := hlock_mid (toCX ⟨t, x⟩)
    (List.mem_map.mpr ⟨⟨t, x⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩) A'' E'' hadm_mid_A''
  set w_code := Fin.append (prefAssign t) (padBitsToM (M := M) x)
  have hslice_eq : A''.slice L₀ w_code = f' w_code := by
    apply Bool.eq_iff_iff.mpr
    rw [Language.slice_eq_true_iff]
    exact (hadm_A''.2.1 _ (by
      rw [List.length_ofFn]
      dsimp only [L₀, codeArity]
      omega)).trans (hofFn_mem_words₂ w_code)
  have hpref_w : projPref w_code = prefAssign t := funext fun i => by
    simp only [projPref, w_code, Fin.append_left]
  have hf'_eval : f' w_code =
      decide (AcceptsCand (enum t.val.1.val) (mid.ext.language ν₀) (List.ofFn x)) := by
    have hex : ∃ t' : StageTask enum M, prefAssign t' = projPref w_code := ⟨t, hpref_w.symm⟩
    dsimp only [f']
    rw [dite_eq_left hex]
    have ht_eq : hex.choose = t := prefAssign.injective (hex.choose_spec.trans hpref_w)
    have hcand_eq : enum hex.choose.val.1.val = enum t.val.1.val :=
      congrArg (fun s : StageTask enum M => enum s.val.1.val) ht_eq
    have hlist_eq : List.ofFn (fun i : Fin hex.choose.val.2.val =>
        w_code (Fin.natAdd (7 * M + 10)
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ hex.choose.val.2.isLt)⟩)) =
        List.ofFn x := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using congrArg (fun s : StageTask enum M => s.val.2.val) ht_eq
      · intro k hk₁ hk₂
        rw [List.getElem_ofFn, List.getElem_ofFn]
        dsimp only [w_code]
        rw [Fin.append_right]
        simp only [List.length_ofFn] at hk₂
        simp [padBitsToM, hk₂]
    rw [hcand_eq, hlist_eq]
  rw [hslice_eq, hf'_eval, decide_eq_true_eq]
  exact hiff_lock

/-- Inverse-limit construction iterating `heller_coding_stage` across all stages `M : ℕ`: yields an
automorphism-invariant multiquadratic extension `(A_inf, E_inf)` that encodes every stage task's
`AcceptsCand` truth table in a single `codeArity M`-bit slice of `A_inf`. -/
private theorem exists_heller_limit_oracle (ν₀ : FieldNaming) (enum : ℕ → NEXPCandidate) :
    ∃ (A_inf : Language Bool) (E_inf : ExtensionOracle A_inf 2),
      AutInvariant E_inf ∧
      ∀ (M : ℕ) (t : StageTask enum M),
        ∃ z_prefix : Fin (7 * M + 10) → Bool,
          ∀ x : Fin t.val.2.val → Bool,
            (AcceptsCand (enum t.val.1.val) (E_inf.language ν₀) (List.ofFn x) ↔
              A_inf.slice (codeArity M) (Fin.append z_prefix (padBitsToM x)) = true) := by
  classical
  let initExt : ExtensionOracle (∅ : Set (List Bool)) 2 :=
    { poly := fun _ _ _ _ _ => 0
      poly_mem_restrictDegree := fun _ _ _ _ _ => Submodule.zero_mem _
      eval_poly := fun _ _ _ _ _ _ => by simp [bitVal] }
  let initBundle : HellerBundle :=
    ⟨∅, initExt, fun _ _ _ _ _ _ => map_zero _, [], fun _ h => nomatch h⟩
  let seq : (M : ℕ) → {b : HellerBundle // lockedWeight b.locked ≤ lockedBudget M} :=
    Nat.rec ⟨initBundle, le_rfl⟩ fun M prev =>
      let hst := heller_coding_stage ν₀ enum M prev.val prev.property
      ⟨hst.choose, hst.choose_spec.1⟩
  have hstage (M : ℕ) :
      AdmissibleExt (codeArity M) (seq M).val.words (seq M).val.ext (seq M).val.locked
        (seq (M + 1)).val.words (seq (M + 1)).val.ext ∧
      ∀ lc ∈ (seq M).val.locked, lc ∈ (seq (M + 1)).val.locked :=
    let hs := (heller_coding_stage ν₀ enum M (seq M).val (seq M).property).choose_spec
    ⟨hs.2.1, hs.2.2.1⟩
  have hadm_le : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ →
      AdmissibleExt (codeArity M₁) (seq M₁).val.words (seq M₁).val.ext (seq M₁).val.locked
        (seq M₂).val.words (seq M₂).val.ext ∧
      (∀ lc ∈ (seq M₁).val.locked, lc ∈ (seq M₂).val.locked) := by
    intro M₁ M₂ hle
    induction M₂, hle using Nat.le_induction with
    | base =>
      exact ⟨AdmissibleExt.refl _ _ _ _ (seq M₁).val.aut_inv (seq M₁).val.sat_locked, fun _ h => h⟩
    | succ k _ ih =>
      have hk := hstage k
      exact ⟨ih.1.trans
          (by
            dsimp only [codeArity]
            omega)
          ih.2 hk.1,
        fun lc hlc => hk.2 lc (ih.2 lc hlc)⟩
  have hlt_codeArity (m : ℕ) : m < codeArity m := by
    dsimp only [codeArity]
    omega
  let A_inf : Language Bool := {w | w ∈ (seq w.length).val.words}
  have hA_agree (M : ℕ) (w : List Bool) (hw : w.length < codeArity M) :
      w ∈ (A_inf : Set (List Bool)) ↔ w ∈ (seq M).val.words := by
    change w ∈ (seq w.length).val.words ↔ w ∈ (seq M).val.words
    rcases le_total w.length M with hlM | hMl
    · exact ((hadm_le hlM).1.2.1 w (hlt_codeArity w.length)).symm
    · exact (hadm_le hMl).1.2.1 w hw
  let E_inf : ExtensionOracle A_inf 2 :=
    { poly := fun p _ k _ m => (seq m).val.ext.poly p k m
      poly_mem_restrictDegree := fun p _ k _ m => (seq m).val.ext.poly_mem_restrictDegree p k m
      eval_poly := fun p _ k _ m z => by
        rw [(seq m).val.ext.eval_poly p k m z]
        have hlen : (List.ofFn z).length < codeArity m :=
          List.length_ofFn.trans_lt (hlt_codeArity m)
        exact congrArg (bitVal (GaloisField p k))
          (decide_eq_decide.mpr (hA_agree m (List.ofFn z) hlen).symm) }
  have hinv_inf : AutInvariant E_inf := fun p _ k _ m g => (seq m).val.aut_inv p k m g
  have hext_agree (M : ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] (m : ℕ)
      (hm : m < codeArity M) : E_inf.poly p k m = (seq M).val.ext.poly p k m := by
    change (seq m).val.ext.poly p k m = (seq M).val.ext.poly p k m
    rcases le_total m M with hmM | hMm
    · exact ((hadm_le hmM).1.2.2.1 p k m (hlt_codeArity m)).symm
    · exact (hadm_le hMm).1.2.2.1 p k m hm
  have hadm_inf (M : ℕ) :
      AdmissibleExt (codeArity M) (seq M).val.words (seq M).val.ext (seq M).val.locked
        A_inf E_inf := by
    refine ⟨hinv_inf, hA_agree M, fun p _ k _ m hm => hext_agree M p k m hm, fun lc hlc => ?_⟩
    set K := max M lc.arity
    have hlc_K : lc ∈ (seq K).val.locked := (hadm_le (le_max_left M lc.arity)).2 lc hlc
    rw [hext_agree K lc.order.1 lc.order.2 lc.arity
      (lt_of_le_of_lt (le_max_right M lc.arity) (hlt_codeArity K))]
    exact (seq K).val.sat_locked lc hlc_K
  refine ⟨A_inf, E_inf, hinv_inf, fun M t => ?_⟩
  obtain ⟨z_prefix, hz⟩ :=
    (heller_coding_stage ν₀ enum M (seq M).val (seq M).property).choose_spec.2.2.2 t
  exact ⟨z_prefix, hz A_inf E_inf (hadm_inf (M + 1))⟩

/-- Shared single-query-layer circuit witness underlying
`exists_NEXPWithOracle_extension_subset_PPolyOracle`: there exist a Boolean oracle `A` and a
multiquadratic extension oracle `E : ExtensionOracle A 2` such that under every naming
`ν : FieldNaming` of the finite fields, every language in `NEXPWithOracle (E.language ν) encBits`
is computed at each input length `n` by a single 2-layer lookup circuit
`(queryLayer src).comp (constLayer n)` of polynomially bounded query arity `q ≤ s n`. -/
theorem exists_NEXPWithOracle_extension_singleQuery_circuits :
    ∃ (A : Language Bool) (E : ExtensionOracle A 2), ∀ ν : FieldNaming,
      ∀ L : Language Bool,
        (L : Set (List Bool)) ∈ NEXPWithOracle (E.language ν) encBits →
          ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
            ∀ n : ℕ, ∃ (q : ℕ) (src : Fin 1 → Fin q → Source n),
              q ≤ s n ∧
              ((queryLayer src).comp (constLayer n)).Computes
                (oracleInterpretation A) (single (L.slice n)) := by
  classical
  obtain ⟨ν₀⟩ : Nonempty FieldNaming := inferInstance
  have : Nonempty NEXPCandidate :=
    ⟨⟨0, 1, ⟨0, fun _ _ _ _ _ => .query () 0⟩, 0, 0, 0⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat NEXPCandidate
  obtain ⟨A_inf, E_inf, hinv_inf, hcode_inf⟩ := exists_heller_limit_oracle ν₀ enum
  refine ⟨A_inf, E_inf, fun ν L hL => ?_⟩
  rw [language_eq_of_autInvariant hinv_inf ν ν₀] at hL
  obtain ⟨p, V, ⟨progV, hcertV, hprogV⟩, hVer⟩ := hL
  obtain ⟨km, st, machine, c, d, hrunV⟩ := hcertV.exists_fin_run_pure_false
  obtain ⟨idx, hidx⟩ := henum ⟨km, st, machine, c, d, p⟩
  let sBound (n : ℕ) : ℕ := codeArity (stageOf enum idx n)
  have hs_poly : PolynomiallyBounded sBound := by
    have hst_poly := polynomiallyBounded_stageOf enum idx
    dsimp only [sBound, codeArity]
    fun_prop
  refine ⟨sBound, hs_poly, fun n => ?_⟩
  set M := stageOf enum idx n
  let t : StageTask enum M :=
    ⟨(⟨idx, Nat.lt_succ_of_le (idx_le_stageOf enum idx n)⟩,
      ⟨n, Nat.lt_succ_of_le (n_le_stageOf enum idx n)⟩), rfl⟩
  obtain ⟨z_pref, hz_spec⟩ := hcode_inf M t
  let src : Fin 1 → Fin (codeArity M) → Source n := fun _ =>
    Fin.addCases (fun i => .inr (z_pref i)) fun j =>
      if hj : j.val < n then .inl ⟨j.val, hj⟩ else .inr false
  refine ⟨codeArity M, src, le_rfl, fun x => ?_⟩
  funext o
  have ho : o = 0 := Subsingleton.elim o 0
  subst ho
  dsimp only [single]
  rw [Circuit.eval_comp, eval_queryLayer]
  have hsub_eq : substitute (src 0) x = Fin.append z_pref (padBitsToM (M := M) x) := by
    funext a
    refine Fin.addCases (fun i => ?_) (fun j => ?_) a
    · simp [src, substitute, Fin.append_left]
    · dsimp only [src, substitute]
      rw [Fin.addCases_right, Fin.append_right]
      by_cases hj : j.val < n <;> simp [padBitsToM, hj]
  rw [hsub_eq]
  apply Bool.eq_iff_iff.mpr
  rw [← hz_spec x, Language.slice_eq_true_iff]
  change (AcceptsCand (enum idx) (E_inf.language ν₀) (List.ofFn x) ↔ List.ofFn x ∈ L)
  refine Iff.trans ?_ (hVer (List.ofFn x)).symm
  rw [hidx]
  simp only [AcceptsCand, List.length_ofFn, encBits_apply]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  have hout_eq :
      ((machine.answerStep (languageOracle (E_inf.language ν₀)))^[
        c * ((encProd encBits encBits (List.ofFn x, w)).length + 1) ^ d]
        (MultiTapeMachine.FiniteConfig.init machine.initial
          (encProd encBits encBits (List.ofFn x, w)))).tapes.output.headD false =
      V (List.ofFn x, w) := by
    rw [← machine.interpret_run_pure_false,
      hrunV (List.ofFn x, w) (languageOracle (E_inf.language ν₀)),
      hprogV (List.ofFn x, w)]
    simp
  rw [hout_eq]

/-- **Aaronson–Wigderson `NEXP ⊄ P/poly` algebrization barrier**
(the polynomial-size `NEXP^{Ã} ⊆ P^A/poly` consequence on p. 27 following
[Aaronson and Wigderson, Section 5.3, Theorem 5.6 (pp. 26–27)][AaronsonWigderson2009], adapting
[Heller][Heller1984]; does not formalize the linear-size `NTIME^{Ã}(2^n) ⊂ SIZE^A(n)` bound of
Theorem 5.6 itself): there exist a Boolean oracle `A : Language Bool` and a multiquadratic
extension oracle `E : ExtensionOracle A 2` such that under every naming `ν : FieldNaming` of the
finite fields, every language in `NEXPWithOracle (E.language ν) encBits` belongs to
`PPolyOracle A` (and hence also to `PPolyOracle (E.language ν)`). -/
theorem exists_NEXPWithOracle_extension_subset_PPolyOracle :
    ∃ (A : Language Bool) (E : ExtensionOracle A 2), ∀ ν : FieldNaming,
      ∀ L : Language Bool,
        (L : Set (List Bool)) ∈ NEXPWithOracle (E.language ν) encBits →
          L ∈ PPolyOracle A ∧ L ∈ PPolyOracle (E.language ν) := by
  classical
  obtain ⟨A_inf, E_inf, hcirc⟩ := exists_NEXPWithOracle_extension_singleQuery_circuits
  refine ⟨A_inf, E_inf, fun ν L hL => ?_⟩
  have hPPolyA : L ∈ PPolyOracle A_inf := by
    obtain ⟨s, hs, hspec⟩ := hcirc ν L hL
    choose q src hq hcomp using hspec
    refine ⟨fun n => (queryLayer (src n)).comp (constLayer n), fun n => max 3 (s n),
      by fun_prop, fun n => ?_⟩
    refine ⟨?_, ?_, hcomp n⟩
    · rw [Circuit.size_comp, size_constLayer, size_queryLayer]
      exact le_max_left 3 _
    · exact ((fanInAtMost_queryLayer (src n)).mono ((hq n).trans (le_max_right 3 _))).comp
        (fanInAtMost_constLayer n _)
  exact ⟨hPPolyA, E_inf.PPolyOracle_subset_language ν hPPolyA⟩

end HellerCollapse

end Cslib.Complexity
