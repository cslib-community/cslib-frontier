/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.BlundoKPS
public import CslibFrontier.Languages.Probabilistic.QueriesWith
public import CslibFrontier.Languages.Probabilistic.Sum
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform

/-!
# Concrete security of bivariate key predistribution against adaptive adversaries

`CslibFrontier.Crypto.Protocols.SecretSharing.BlundoKPS` proves that the key of one fixed pair is
uniform and independent of the key polynomials of one fixed coalition of at most `t` other parties
(`coalition_indepUniform`), and that `t + 1` parties recover every key
(`collusionRecover_pairKey`). This module states the security of the scheme as a game against an
adversary that chooses what to learn as it goes, and locates the threshold exactly.

Parties are identified with field elements. The adversary may corrupt a party, which returns its
key polynomial, and may ask for the key of a pair, as when a session key leaks. Each request may
depend on the answers to the earlier ones. The adversary then names a target pair, receives a
challenge, and may make further requests before it answers. In `keyGame` the challenge is the key
of the target or an independent uniform field element. The requests must be fresh for the target
(`FreshFor`): no target party is corrupted, and every requested key involves a party outside the
target pair. A run that is not fresh counts as `false` in both games.

An adversary with at most `q` requests of either kind, before and after the challenge, has
advantage `0` when `q ≤ t` (`keyGame_indistinguishableWithin`). So the scheme tolerates any mix of
corruptions and leaked keys up to `t` in total, chosen adaptively. For the proof, each request
that is fresh for the target is blocked by one of its parties outside the target pair. A master
polynomial that vanishes on the key polynomials of the at most `t` blocking parties and has key
`1` at the target exists by the fixed-coalition statement. Adding a multiple of it changes no
answer, hence no later request, and shifts the target key. The shift depends on the run, but it
is the same before and after shifting, so it is a bijection of the master polynomials for each
fixed challenge value.

The threshold is sharp for every mix. With `t + 1` helper parties, the `interpolationAttack`
learns the key that each helper shares with one target party, by corrupting the helper or by
asking for that key, as a predicate `corrupt` on the helpers prescribes. It makes one request per
helper in phase 1 (`queriesWith_interpolationAttack`), zero requests after the challenge
(`queriesWith_interpolationAttack_test`, `queriesSatisfy_interpolationAttack`), and recognizes the
target key with advantage `1 - 1 / |F|` (`advantage_keyGame_interpolationAttack`). In particular
`t + 1` leaked keys break a pair without any corruption.

The games count requests and not running time. A randomized adversary is a distribution over
deterministic strategies; the strategies and their tests are arbitrary functions. Requests for a
key between the two target parties and themselves, such as the key of a target party with itself,
are excluded by `FreshFor` together with the target key; nothing is proved about them.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.Strategy`: a deterministic adaptive strategy,
  an oracle program over `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.requestSpec` that returns
  a `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.Guess`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.IsRequestBounded`: at most `q` requests in
  total.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.FreshFor`: a request avoids the target pair.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.keyGame`: the key-indistinguishability game.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.interpolationAttack`: the attack with `t + 1`
  helpers.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.keyGame_indistinguishableWithin`: advantage `0`
  for at most `t` adaptive requests.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.advantage_keyGame_interpolationAttack`: advantage
  `1 - 1 / |F|` with `t + 1` requests.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.isRequestBounded_interpolationAttack`: the
  attack makes one request for each helper.

## References

The scheme is the one formalized in the underlying module, which names its background sources
without locators; no source was consulted here. The game, the freshness condition and the proof
are this module's formulation.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.BlundoKPS

open Cslib Cslib.Probability
open scoped NNReal ENNReal

/-- A request of an adversary: `Sum.inl x` corrupts the party `x` and `Sum.inr (x, y)` asks for
the key of the parties `x` and `y`. -/
abbrev Request (F : Type) : Type := F ⊕ F × F

/-- A corruption is answered by a key polynomial and a key request by a field element. -/
abbrev requestSpec (F : Type) [Semiring F] : OracleSpec (Request F) :=
  OracleSpec.sum (fun _ : F => Polynomial F) (fun _ : F × F => F)

/-- The output of the first phase of a strategy: the two parties of the target pair, and what the
strategy does with the challenge key. -/
structure Guess (F : Type) [Semiring F] where
  /-- The first party of the target pair. -/
  left : F
  /-- The second party of the target pair. -/
  right : F
  /-- The second phase: given the challenge key, further requests and then a verdict. -/
  test : F → OracleComp (requestSpec F) Bool

/-- A deterministic adaptive strategy: each request may depend on the answers to the earlier
ones. -/
abbrev Strategy (F : Type) [Semiring F] : Type := OracleComp (requestSpec F) (Guess F)

/-- The strategy makes at most `q` requests in total, before and after it receives the challenge
key, whatever the answers and the challenge. -/
@[expose] def IsRequestBounded {F : Type} [Semiring F] (P : Strategy F) (q : ℕ) : Prop :=
  ∀ k, (P >>= fun g => g.test k).IsQueryBounded q

section Answer

variable {F : Type} [CommSemiring F] {t : ℕ}

/-- The dealer's answer to a request under the master polynomial `A`: the key polynomial of a
corrupted party, or the key of a pair. -/
@[expose] noncomputable def answer (A : SymBivar F t) : (r : Request F) → requestSpec F r
  | .inl x => keyPoly A x
  | .inr p => pairKey A p.1 p.2

end Answer

section Fixed

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {t : ℕ}

omit [Field F] [Fintype F] [DecidableEq F] in
/-- The request avoids the target pair `u`, `v`: a corrupted party is neither of them, and a
requested key involves a party other than them. -/
@[expose] def FreshFor (u v : F) : Request F → Prop
  | .inl x => x ≠ u ∧ x ≠ v
  | .inr p => (p.1 ≠ u ∧ p.1 ≠ v) ∨ (p.2 ≠ u ∧ p.2 ≠ v)

omit [Field F] [Fintype F] in
instance (u v : F) : DecidablePred (FreshFor u v)
  | .inl x => inferInstanceAs (Decidable (x ≠ u ∧ x ≠ v))
  | .inr p => inferInstanceAs (Decidable ((p.1 ≠ u ∧ p.1 ≠ v) ∨ (p.2 ≠ u ∧ p.2 ≠ v)))

/-- The key-indistinguishability experiment for one strategy. The dealer draws a uniform master
polynomial and answers the requests of the strategy, which names a target pair. The strategy then
receives the key of the target (`real = true`) or an independent uniform field element
(`real = false`) and continues. The outcome is its verdict if all requests of both phases are
fresh for the target, and `false` otherwise. -/
@[expose] noncomputable def keyRun (t : ℕ) (real : Bool) (P : Strategy F) : Game :=
  (PMF.uniformOfFintype (SymBivar F t)).bind fun A =>
    let g : Guess F := OracleComp.interpret (m := Id) (answer A) P
    (if real then PMF.pure (pairKey A g.left g.right) else PMF.uniformOfFintype F).map fun k =>
      (OracleComp.interpret (m := Id) (answer A) (g.test k) : Bool) &&
        decide (∀ r ∈ OracleComp.queriesWith (answer A) P ++
          OracleComp.queriesWith (answer A) (g.test k), FreshFor g.left g.right r)

/-- The key-indistinguishability game of the `t`-secure key predistribution scheme against a
randomized adaptive adversary, given as a distribution over deterministic strategies. -/
@[expose] noncomputable def keyGame (t : ℕ) (real : Bool) (adversary : PMF (Strategy F)) : Game :=
  adversary.bind (keyRun t real)

/-! ### Security below the threshold -/

omit [Field F] [Fintype F] in
/-- A party of a request that is neither `u` nor `v`, when the request is fresh for them. -/
private def blocker (u v : F) : Request F → F
  | .inl x => x
  | .inr p => if p.1 ≠ u ∧ p.1 ≠ v then p.1 else p.2

omit [Field F] [Fintype F] in
private theorem blocker_ne {u v : F} {r : Request F} (h : FreshFor u v r) :
    blocker u v r ≠ u ∧ blocker u v r ≠ v := by
  rcases r with x | p
  · exact h
  · by_cases hp : p.1 ≠ u ∧ p.1 ≠ v
    · simpa only [blocker, ite_eq_left hp] using hp
    · simpa only [blocker, ite_eq_right hp] using h.resolve_left hp

omit [Fintype F] [DecidableEq F] in
/-- A master polynomial that gives a coalition `C` of at most `t` parties zero key polynomials
and has key `1` at a pair outside `C`. -/
private theorem exists_hidden_shift [Finite F] {C : Finset F} (hC : C.card ≤ t) {u v : F}
    (hu : u ∉ C) (hv : v ∉ C) :
    ∃ S : SymBivar F t, (∀ x ∈ C, keyPoly S x = 0) ∧ pairKey S u v = 1 := by
  classical
  have := Fintype.ofFinite F
  let e := Fintype.equivFin F
  have h := coalition_indepUniform (t := t) (C.map e.toEmbedding) (by rwa [Finset.card_map])
    (fun i => e.symm i) e.symm.injective (u := e u) (v := e v) (by simpa using hu)
    (by simpa using hv)
  have hsupp : ((fun w : C.map e.toEmbedding => keyPoly (0 : SymBivar F t) (e.symm w.val)),
      (1 : F)) ∈ ((PMF.uniformOfFintype (SymBivar F t)).map fun A =>
        ((fun w : C.map e.toEmbedding => keyPoly A (e.symm w.val)),
          pairKey A (e.symm (e u)) (e.symm (e v)))).support := by
    rw [h.map_pair_eq, PMF.mem_support_bind_iff]
    exact ⟨_, (PMF.mem_support_map_iff _ _ _).mpr ⟨0, PMF.mem_support_uniformOfFintype 0, rfl⟩,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨1, PMF.mem_support_uniformOfFintype 1, rfl⟩⟩
  obtain ⟨S, -, hS⟩ := (PMF.mem_support_map_iff _ _ _).mp hsupp
  obtain ⟨hview, hkey⟩ := Prod.mk.inj hS
  refine ⟨S, fun x hx => ?_, by simpa using hkey⟩
  have hx' := congrFun hview ⟨e x, Finset.mem_map_of_mem _ hx⟩
  simpa [keyPoly] using hx'

omit [Fintype F] [DecidableEq F] in
/-- For at most `t` requests that are fresh for `u` and `v`, a master polynomial whose multiples
change no answer and add to the key of `u` and `v`. -/
private theorem exists_shift_of_fresh [Finite F] {L : List (Request F)} (hL : L.length ≤ t)
    {u v : F} (hfresh : ∀ r ∈ L, FreshFor u v r) :
    ∃ S : SymBivar F t,
      (∀ (A : SymBivar F t) (c : F), ∀ r ∈ L, answer (A + c • S) r = answer A r) ∧
        ∀ (A : SymBivar F t) (c : F), pairKey (A + c • S) u v = pairKey A u v + c := by
  classical
  obtain ⟨S, hS, hkey⟩ := exists_hidden_shift (t := t) (C := (L.map (blocker u v)).toFinset)
    ((List.toFinset_card_le _).trans (by simpa using hL)) (u := u) (v := v)
    (fun h => by
      obtain ⟨r, hr, hru⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact (blocker_ne (hfresh r hr)).1 hru)
    (fun h => by
      obtain ⟨r, hr, hrv⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact (blocker_ne (hfresh r hr)).2 hrv)
  refine ⟨S, fun A c r hr => ?_, fun A c => by rw [pairKey_add, pairKey_smul, hkey, mul_one]⟩
  have hb : keyPoly S (blocker u v r) = 0 :=
    hS _ (List.mem_toFinset.mpr (List.mem_map_of_mem hr))
  rcases r with x | p
  · change keyPoly (A + c • S) x = keyPoly A x
    rw [keyPoly_add, keyPoly_smul, show keyPoly S x = 0 from hb, mul_zero, add_zero]
  · change pairKey (A + c • S) p.1 p.2 = pairKey A p.1 p.2
    have hzero : pairKey S p.1 p.2 = 0 := by
      by_cases hp : p.1 ≠ u ∧ p.1 ≠ v
      · rw [← eval_keyPoly,
          show keyPoly S p.1 = 0 by simpa only [blocker, ite_eq_left hp] using hb,
          Polynomial.eval_zero]
      · rw [pairKey_symm, ← eval_keyPoly,
          show keyPoly S p.2 = 0 by simpa only [blocker, ite_eq_right hp] using hb,
          Polynomial.eval_zero]
    rw [pairKey_add, pairKey_smul, hzero, mul_zero, add_zero]

/-- The shift of `exists_shift_of_fresh` for the requests `L` and the pair `u`, `v`, and zero if
there are more than `t` requests or one of them is not fresh. -/
private noncomputable def shiftOf (t : ℕ) (L : List (Request F)) (u v : F) : SymBivar F t :=
  open scoped Classical in
  if h : L.length ≤ t ∧ ∀ r ∈ L, FreshFor u v r then (exists_shift_of_fresh h.1 h.2).choose else 0

private theorem answer_add_smul_shiftOf (L : List (Request F)) (u v : F) (A : SymBivar F t)
    (c : F) : ∀ r ∈ L, answer (A + c • shiftOf t L u v) r = answer A r := by
  rw [shiftOf]
  split_ifs with h
  · exact (exists_shift_of_fresh h.1 h.2).choose_spec.1 A c
  · intro r _
    rw [show A + c • (0 : SymBivar F t) = A by ext i j; simp]

private theorem pairKey_add_smul_shiftOf {L : List (Request F)} {u v : F} (hL : L.length ≤ t)
    (hfresh : ∀ r ∈ L, FreshFor u v r) (A : SymBivar F t) (c : F) :
    pairKey (A + c • shiftOf t L u v) u v = pairKey A u v + c := by
  rw [shiftOf, dite_eq_left ⟨hL, hfresh⟩]
  exact (exists_shift_of_fresh hL hfresh).choose_spec.2 A c

/-- **Hidden shift.** Let at most `t` requests `log`, a pair `u`, `v` and a bit `b` be determined
by the answers to the requests. On the event that `b` holds and the requests are fresh for the
pair, the key of the pair is uniform: comparing it with a fixed `g` has the same law as comparing
an independent uniform field element with `g`. -/
private theorem bind_fresh_key_eq (log : SymBivar F t → List (Request F))
    (u v : SymBivar F t → F) (b : SymBivar F t → Bool) (hlen : ∀ A, (log A).length ≤ t)
    (hloc : ∀ A A', (∀ r ∈ log A, answer A' r = answer A r) →
      log A' = log A ∧ u A' = u A ∧ v A' = v A ∧ b A' = b A) (g : F) :
    ((PMF.uniformOfFintype (SymBivar F t)).bind fun A =>
        PMF.pure ((b A && decide (∀ r ∈ log A, FreshFor (u A) (v A) r)) &&
          decide (g = pairKey A (u A) (v A)))) =
      (PMF.uniformOfFintype (SymBivar F t)).bind fun A =>
        (PMF.uniformOfFintype F).bind fun c =>
          PMF.pure ((b A && decide (∀ r ∈ log A, FreshFor (u A) (v A) r)) && decide (c = g)) := by
  let φ : F → SymBivar F t → SymBivar F t := fun c A => A + c • shiftOf t (log A) (u A) (v A)
  have hφ : ∀ c A, log (φ c A) = log A ∧ u (φ c A) = u A ∧ v (φ c A) = v A ∧ b (φ c A) = b A :=
    fun c A => hloc A (φ c A) (answer_add_smul_shiftOf _ _ _ A c)
  have hinv : ∀ c A, φ (-c) (φ c A) = A := fun c A => by
    change φ c A + (-c) • shiftOf t (log (φ c A)) (u (φ c A)) (v (φ c A)) = A
    rw [(hφ c A).1, (hφ c A).2.1, (hφ c A).2.2.1]
    ext i j
    simp only [φ, add_coeff, smul_coeff]
    ring
  have hbij : ∀ c, Function.Bijective (φ c) := fun c =>
    Function.bijective_iff_has_inverse.mpr
      ⟨φ (-c), hinv c, fun A => by simpa only [neg_neg] using hinv (-c) A⟩
  let R : SymBivar F t → Game := fun A =>
    PMF.pure ((b A && decide (∀ r ∈ log A, FreshFor (u A) (v A) r)) &&
      decide (g = pairKey A (u A) (v A)))
  have hshift : ∀ c A, R (φ c A) =
      PMF.pure ((b A && decide (∀ r ∈ log A, FreshFor (u A) (v A) r)) &&
        decide (pairKey A (u A) (v A) + c = g)) := fun c A => by
    simp only [R, (hφ c A).1, (hφ c A).2.1, (hφ c A).2.2.1, (hφ c A).2.2.2]
    by_cases hfresh : ∀ r ∈ log A, FreshFor (u A) (v A) r
    · rw [pairKey_add_smul_shiftOf (hlen A) hfresh, decide_eq_decide.mpr eq_comm]
    · simp only [hfresh, decide_false, Bool.and_false, Bool.false_and]
  calc (PMF.uniformOfFintype (SymBivar F t)).bind R
      = (PMF.uniformOfFintype F).bind fun _ => (PMF.uniformOfFintype (SymBivar F t)).bind R :=
        (PMF.bind_const _ _).symm
    _ = (PMF.uniformOfFintype F).bind fun c =>
          (PMF.uniformOfFintype (SymBivar F t)).bind fun A => R (φ c A) :=
        congrArg _ (funext fun c =>
          (PMF.uniformOfFintype_bind_bijective (hbij c) fun _ => rfl).symm)
    _ = (PMF.uniformOfFintype (SymBivar F t)).bind fun A =>
          (PMF.uniformOfFintype F).bind fun c => R (φ c A) := PMF.bind_comm _ _ _
    _ = _ := congrArg _ (funext fun A => by
        simp only [hshift]
        exact PMF.uniformOfFintype_bind_add_left (pairKey A (u A) (v A)) fun x =>
          PMF.pure ((b A && decide (∀ r ∈ log A, FreshFor (u A) (v A) r)) && decide (x = g)))

omit [Fintype F] [DecidableEq F] in
/-- Locality and query-length bound for the two-phase trace of `P` at challenge `k`. -/
private theorem keyRun_view_local {P : Strategy F} {q : ℕ} (hP : IsRequestBounded P q)
    (hq : q ≤ t) (k : F) :
    let run : SymBivar F t → Guess F := fun A => OracleComp.interpret (m := Id) (answer A) P
    let log : SymBivar F t → List (Request F) := fun A =>
      OracleComp.queriesWith (answer A) P ++ OracleComp.queriesWith (answer A) ((run A).test k)
    let bit : SymBivar F t → Bool := fun A =>
      OracleComp.interpret (m := Id) (answer A) ((run A).test k)
    (∀ A, (log A).length ≤ t) ∧
      ∀ A A', (∀ r ∈ log A, answer A' r = answer A r) →
        log A' = log A ∧ (run A').left = (run A).left ∧ (run A').right = (run A).right ∧
          bit A' = bit A := by
  refine ⟨fun A => ?_, fun A A' h => ?_⟩
  · have h := OracleComp.IsQueryBounded.length_queriesWith_le (answer A) (hP k)
    rw [OracleComp.queriesWith_bind] at h
    exact h.trans hq
  · let run : SymBivar F t → Guess F := fun B => OracleComp.interpret (m := Id) (answer B) P
    obtain ⟨hrun, hlog⟩ := OracleComp.interpret_id_congr (answer A) (answer A') P fun r hr =>
      h r (List.mem_append_left _ hr)
    have hrun' : run A' = run A := hrun
    obtain ⟨hbit, hlog'⟩ := OracleComp.interpret_id_congr (answer A) (answer A')
      ((run A).test k) fun r hr => h r (List.mem_append_right _ hr)
    refine ⟨?_, congrArg Guess.left hrun', congrArg Guess.right hrun', ?_⟩
    · change OracleComp.queriesWith (answer A') P ++
          OracleComp.queriesWith (answer A') ((run A').test k) =
        OracleComp.queriesWith (answer A) P ++
          OracleComp.queriesWith (answer A) ((run A).test k)
      rw [hrun', hlog, hlog']
    · change OracleComp.interpret (m := Id) (answer A') ((run A').test k) =
        OracleComp.interpret (m := Id) (answer A) ((run A).test k)
      rw [hrun']
      exact hbit

/-- A strategy with at most `t` requests accepts the key of its target and a uniform field
element with the same probability. -/
private theorem keyRun_true_apply_true_eq {P : Strategy F} {q : ℕ} (hP : IsRequestBounded P q)
    (hq : q ≤ t) : (keyRun t true P) true = (keyRun t false P) true := by
  let run : SymBivar F t → Guess F := fun A => OracleComp.interpret (m := Id) (answer A) P
  let key : SymBivar F t → F := fun A => pairKey A (run A).left (run A).right
  let log : SymBivar F t → F → List (Request F) := fun A k =>
    OracleComp.queriesWith (answer A) P ++ OracleComp.queriesWith (answer A) ((run A).test k)
  let bit : SymBivar F t → F → Bool := fun A k =>
    OracleComp.interpret (m := Id) (answer A) ((run A).test k)
  let O : SymBivar F t → F → Bool := fun A k =>
    bit A k && decide (∀ r ∈ log A k, FreshFor (run A).left (run A).right r)
  let μ₁ : PMF (Bool × F) :=
    (PMF.uniformOfFintype (SymBivar F t)).map fun A => (O A (key A), key A)
  let μ₂ : PMF (Bool × F) :=
    (PMF.uniformOfFintype (SymBivar F t)).bind fun A =>
      (PMF.uniformOfFintype F).map fun c => (O A c, c)
  have hreal : keyRun t true P = μ₁.map Prod.fst := by
    simp only [keyRun, ite_true, PMF.pure_map, μ₁, PMF.map_comp, Function.comp_def]
    rfl
  have hrand : keyRun t false P = μ₂.map Prod.fst := by
    simp only [keyRun, Bool.false_eq_true, ite_false, μ₂, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    rfl
  have hmatch : ∀ g : F,
      (μ₁.map fun p => p.1 && decide (p.2 = g)) =
        μ₂.map fun p => p.1 && decide (p.2 = g) := fun g => by
    have h₁ : (μ₁.map fun p => p.1 && decide (p.2 = g)) =
        (PMF.uniformOfFintype (SymBivar F t)).bind fun A =>
          PMF.pure (O A g && decide (g = key A)) := by
      simp only [μ₁, PMF.map_comp, Function.comp_def]
      rw [← PMF.bind_pure_comp]
      refine congrArg _ (funext fun A => ?_)
      by_cases hkg : key A = g
      · simp only [Function.comp_def, hkg, decide_true, Bool.and_true]
      · have hgk : g ≠ key A := Ne.symm hkg
        simp only [Function.comp_def, hkg, hgk, decide_false, Bool.and_false]
    have h₂ : (μ₂.map fun p => p.1 && decide (p.2 = g)) =
        (PMF.uniformOfFintype (SymBivar F t)).bind fun A =>
          (PMF.uniformOfFintype F).bind fun c =>
            PMF.pure (O A g && decide (c = g)) := by
      rw [show μ₂ = (PMF.uniformOfFintype (SymBivar F t)).bind fun A =>
          (PMF.uniformOfFintype F).map fun c => (O A c, c) from rfl, PMF.map_bind]
      refine congrArg _ (funext fun A => ?_)
      rw [PMF.map_comp, ← PMF.bind_pure_comp]
      refine congrArg _ (funext fun c => ?_)
      by_cases hcg : c = g
      · simp only [Function.comp_def, hcg, decide_true, Bool.and_true]
      · simp only [Function.comp_def, hcg, decide_false, Bool.and_false]
    obtain ⟨hlen, hloc⟩ := keyRun_view_local (t := t) hP hq g
    rw [h₁, h₂]
    exact bind_fresh_key_eq (fun A => log A g) (fun A => (run A).left)
      (fun A => (run A).right) (fun A => bit A g) hlen hloc g
  rw [hreal, hrand, PMF.map_fst_apply_true_eq_card_mul_uniform_guess μ₁,
    PMF.map_fst_apply_true_eq_card_mul_uniform_guess μ₂]
  simp only [hmatch]

/-! ### The interpolation attack above the threshold -/

omit [Fintype F] [DecidableEq F] in
/-- Ask for the key that `x` shares with `v`: read it off the key polynomial of `x` if
`corrupt x`, and request the key otherwise. -/
private noncomputable def askKey (corrupt : F → Bool) (v x : F) :
    OracleComp (requestSpec F) F :=
  if corrupt x then
    (fun p : Polynomial F => p.eval v) <$> OracleComp.query (spec := requestSpec F) (Sum.inl x)
  else OracleComp.query (spec := requestSpec F) (Sum.inr (x, v))

omit [Fintype F] in
/-- Ask for the keys that the parties `xs` share with `v`, and tabulate them. -/
private noncomputable def collectKeys (corrupt : F → Bool) (v : F) :
    List F → OracleComp (requestSpec F) (F → F)
  | [] => pure fun _ => 0
  | x :: xs => do
    let y ← askKey corrupt v x
    let keys ← collectKeys corrupt v xs
    pure (Function.update keys x y)

omit [Fintype F] in
/-- The interpolation attack on the pair `u`, `v` with the helpers `xs`. For each helper `x` it
obtains the key of `x` and `v`, from the key polynomial of `x` if `corrupt x` and by a key request
otherwise. It interpolates the key polynomial of `v` through these keys and, without further
requests, accepts the challenge key exactly when it is the value of that polynomial at `u`. -/
noncomputable def interpolationAttack (corrupt : F → Bool) (xs : List F) (u v : F) :
    Strategy F :=
  (fun keys => ⟨u, v, fun k =>
    pure (decide (k = collusionRecover xs.toFinset id u fun w => keys w))⟩) <$>
      collectKeys corrupt v xs

omit [Fintype F] [DecidableEq F] in
private theorem interpret_askKey (A : SymBivar F t) (corrupt : F → Bool) (v x : F) :
    OracleComp.interpret (m := Id) (answer A) (askKey corrupt v x) = pairKey A x v := by
  rw [askKey]
  split_ifs
  · exact eval_keyPoly A x v
  · rfl

omit [Fintype F] [DecidableEq F] in
private theorem queriesWith_askKey (ans : (r : Request F) → requestSpec F r)
    (corrupt : F → Bool) (v x : F) :
    OracleComp.queriesWith ans (askKey corrupt v x) =
      [if corrupt x then Sum.inl x else Sum.inr (x, v)] := by
  rw [askKey]
  split_ifs <;> simp

omit [Fintype F] in
private theorem interpret_collectKeys (A : SymBivar F t) (corrupt : F → Bool) (v : F) :
    ∀ (xs : List F) {w : F}, w ∈ xs →
      (OracleComp.interpret (m := Id) (answer A) (collectKeys corrupt v xs) : F → F) w =
        pairKey A w v
  | x :: xs, w, hw => by
    have hstep : OracleComp.interpret (m := Id) (answer A) (collectKeys corrupt v (x :: xs)) =
        Function.update (OracleComp.interpret (m := Id) (answer A) (collectKeys corrupt v xs)) x
          (pairKey A x v) := by
      rw [collectKeys, OracleComp.interpret_bind, interpret_askKey]
      change OracleComp.interpret (m := Id) (answer A) (collectKeys corrupt v xs >>= fun keys =>
        pure (Function.update keys x (pairKey A x v))) = _
      rw [OracleComp.interpret_bind]
      rfl
    rw [hstep]
    by_cases hwx : w = x
    · rw [hwx, Function.update_self]
    · rw [Function.update_of_ne hwx]
      exact interpret_collectKeys A corrupt v xs ((List.mem_cons.mp hw).resolve_left hwx)

omit [Fintype F] in
private theorem queriesWith_collectKeys (ans : (r : Request F) → requestSpec F r)
    (corrupt : F → Bool) (v : F) (xs : List F) :
    OracleComp.queriesWith ans (collectKeys corrupt v xs) =
      xs.map fun x => if corrupt x then Sum.inl x else Sum.inr (x, v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [collectKeys, OracleComp.queriesWith_bind, queriesWith_askKey,
      OracleComp.queriesWith_pure, List.append_nil, List.map_cons, ih, List.singleton_append]

omit [Fintype F] in
/-- In phase 1 against any handler `ans`, `interpolationAttack corrupt xs u v` makes one
request per helper `x` in `xs`: corrupting `x` (`Sum.inl x`) when `corrupt x = true`, and
asking for the key of `x` and `v` (`Sum.inr (x, v)`) when `corrupt x = false`. -/
theorem queriesWith_interpolationAttack (ans : (r : Request F) → requestSpec F r)
    (corrupt : F → Bool) (xs : List F) (u v : F) :
    OracleComp.queriesWith ans (interpolationAttack corrupt xs u v) =
      xs.map fun x => if corrupt x then Sum.inl x else Sum.inr (x, v) := by
  rw [interpolationAttack, OracleComp.queriesWith_map, queriesWith_collectKeys]

omit [Fintype F] in
/-- Phase 2 of `interpolationAttack corrupt xs u v` makes no requests after receiving the
challenge key. -/
@[simp] theorem queriesWith_interpolationAttack_test
    (ans : (r : Request F) → requestSpec F r) (corrupt : F → Bool) (xs : List F) (u v k : F) :
    OracleComp.queriesWith ans
      ((OracleComp.interpret (m := Id) ans (interpolationAttack corrupt xs u v)).test k) = [] := by
  rw [interpolationAttack, OracleComp.interpret_map]
  rfl

omit [Fintype F] in
/-- Across both phases, every request of `interpolationAttack corrupt xs u v` satisfies any
predicate `p` holding on each helper's prescribed request. -/
theorem queriesSatisfy_interpolationAttack {p : Request F → Prop} (corrupt : F → Bool)
    {xs : List F} {u v : F}
    (hp : ∀ x ∈ xs, p (if corrupt x then Sum.inl x else Sum.inr (x, v))) (k : F) :
    OracleComp.QueriesSatisfy p (interpolationAttack corrupt xs u v >>= fun g => g.test k) := by
  rw [interpolationAttack, bind_map_left]
  refine OracleComp.QueriesSatisfy.bind ?_ fun _ => OracleComp.QueriesSatisfy.pure _
  induction xs with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons x xs ih =>
    have hask : OracleComp.QueriesSatisfy p (askKey corrupt v x) := by
      have hx := hp x List.mem_cons_self
      rw [askKey]
      split_ifs with hc
      · simp only [hc, ↓reduceIte] at hx
        simpa using OracleComp.QueriesSatisfy.query hx
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx
        exact OracleComp.QueriesSatisfy.query hx
    exact hask.bind fun _ => (ih fun z hz => hp z (List.mem_cons_of_mem _ hz)).bind fun _ =>
      OracleComp.QueriesSatisfy.pure _

omit [Fintype F] in
private theorem isQueryBounded_collectKeys (corrupt : F → Bool) (v : F) (xs : List F) :
    (collectKeys corrupt v xs).IsQueryBounded xs.length := by
  induction xs with
  | nil => exact .pure _ 0
  | cons x xs ih =>
    have hask : (askKey corrupt v x).IsQueryBounded 1 := by
      rw [askKey]
      split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
      · exact OracleComp.IsCostBounded.query _
    refine (hask.bind fun _ => ih.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
    rw [List.length_cons]
    omega

omit [Fintype F] in
/-- The interpolation attack makes at most `xs.length` requests in total across both phases; see
`queriesWith_interpolationAttack` and `queriesWith_interpolationAttack_test` for the exact
phase-1 request list and zero phase-2 requests. -/
theorem isRequestBounded_interpolationAttack (corrupt : F → Bool) (xs : List F) (u v : F) :
    IsRequestBounded (interpolationAttack corrupt xs u v) xs.length := fun k => by
  rw [interpolationAttack, bind_map_left]
  exact (isQueryBounded_collectKeys corrupt v xs).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- With at least `t + 1` distinct helpers other than `u` and `v`, the attack is fresh and its
test compares the challenge key with the key of `u` and `v`. -/
private theorem keyRun_interpolationAttack (real : Bool) (corrupt : F → Bool) {xs : List F}
    (hxs : xs.Nodup) (hlen : t + 1 ≤ xs.length) {u v : F} (hu : u ∉ xs) (hv : v ∉ xs) :
    keyRun t real (interpolationAttack corrupt xs u v) =
      (PMF.uniformOfFintype (SymBivar F t)).bind fun A =>
        (if real then PMF.pure (pairKey A u v) else PMF.uniformOfFintype F).map fun k =>
          decide (k = pairKey A u v) := by
  unfold keyRun
  refine congrArg _ (funext fun A => ?_)
  have hg : OracleComp.interpret (m := Id) (answer A) (interpolationAttack corrupt xs u v) =
      (⟨u, v, fun k => pure (decide (k = pairKey A u v))⟩ : Guess F) := by
    rw [interpolationAttack, OracleComp.interpret_map]
    change (⟨u, v, fun k => pure (decide (k = collusionRecover xs.toFinset id u fun w =>
      (OracleComp.interpret (m := Id) (answer A) (collectKeys corrupt v xs) : F → F) w))⟩ :
        Guess F) = _
    have hrec : collusionRecover xs.toFinset id u (fun w => pairKey A w.val v) =
        pairKey A u v :=
      collusionRecover_pairKey A xs.toFinset (by rwa [List.toFinset_card_of_nodup hxs]) id
        (Set.injOn_id _) u v
    rw [show (fun w : xs.toFinset => (OracleComp.interpret (m := Id) (answer A)
        (collectKeys corrupt v xs) : F → F) w) = fun w => pairKey A w.val v from
      funext fun w => interpret_collectKeys A corrupt v xs (List.mem_toFinset.mp w.property),
      hrec]
  have hfresh : ∀ r ∈ OracleComp.queriesWith (answer A) (interpolationAttack corrupt xs u v),
      FreshFor u v r := fun r hr => by
    rw [queriesWith_interpolationAttack] at hr
    obtain ⟨x, hx, hreq⟩ := List.mem_map.mp hr
    split_ifs at hreq <;> subst hreq
    · exact ⟨ne_of_mem_of_not_mem hx hu, ne_of_mem_of_not_mem hx hv⟩
    · exact Or.inl ⟨ne_of_mem_of_not_mem hx hu, ne_of_mem_of_not_mem hx hv⟩
  simp only [hg, OracleComp.interpret_pure, OracleComp.queriesWith_pure, List.append_nil,
    decide_eq_true hfresh, Bool.and_true]
  rfl

/-- **The threshold is sharp.** With at least `t + 1` distinct helpers other than the target
parties, `interpolationAttack` distinguishes the target key from a uniform field element with
advantage `1 - 1 / |F|` (making `t + 1` phase-1 requests as specified by
`queriesWith_interpolationAttack` and `queriesSatisfy_interpolationAttack`). -/
theorem advantage_keyGame_interpolationAttack (corrupt : F → Bool) {xs : List F}
    (hxs : xs.Nodup) (hlen : t + 1 ≤ xs.length) {u v : F} (hu : u ∉ xs) (hv : v ∉ xs) :
    Game.advantage (keyGame t true (PMF.pure (interpolationAttack corrupt xs u v)))
        (keyGame t false (PMF.pure (interpolationAttack corrupt xs u v))) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ := by
  have hreal : keyGame t true (PMF.pure (interpolationAttack corrupt xs u v)) =
      PMF.pure true := by
    rw [keyGame, PMF.pure_bind, keyRun_interpolationAttack true corrupt hxs hlen hu hv]
    simp only [ite_true, PMF.pure_map, decide_true, PMF.bind_const]
  have hinner : ∀ A : SymBivar F t, ((if false = true then PMF.pure (pairKey A u v)
      else PMF.uniformOfFintype F).map fun k => decide (k = pairKey A u v)) true =
        (Fintype.card F : ℝ≥0∞)⁻¹ := fun A => by
    simp only [Bool.false_eq_true, ite_false, PMF.map_decide_eq_apply_true,
      PMF.uniformOfFintype_apply]
  have hrand : (keyGame t false (PMF.pure (interpolationAttack corrupt xs u v))) true =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
    rw [keyGame, PMF.pure_bind, keyRun_interpolationAttack false corrupt hxs hlen hu hv,
      PMF.bind_apply]
    simp only [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability, hrand,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

end Fixed

variable {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]

/-- **Security of bivariate key predistribution against adaptive adversaries, concretely.** A
randomized adversary adaptively corrupts parties and asks for keys of pairs, names a target pair,
and continues after it receives the challenge. If it makes at most `q` requests in total, all
fresh for the target, it distinguishes the key of the target from a uniform field element with
advantage `0` when `q ≤ t`. For `q > t` the bound is the trivial `1`, and
`advantage_keyGame_interpolationAttack` shows that `1 - 1 / |F|` is reached at `q = t + 1`
(whenever `t + 2 ≤ |F|`, or `t + 3 ≤ |F|` for distinct target parties). -/
theorem keyGame_indistinguishableWithin (t : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (A : ∀ κ, PMF (Strategy (F κ))) κ => keyGame (t κ) true (A κ))
      (fun A κ => keyGame (t κ) false (A κ))
      (fun κ (q : ℕ) A => ∀ P ∈ (A κ).support, IsRequestBounded P q)
      (fun κ q => if q ≤ t κ then 0 else 1) := fun κ q A hA => by
  change Game.advantage (keyGame (t κ) true (A κ)) (keyGame (t κ) false (A κ)) ≤
    if q ≤ t κ then 0 else 1
  split_ifs with hq
  · refine Game.advantage_bind_le_of_support _ _ _ fun P hP => ?_
    change nndist ((keyRun (t κ) true P) true).toNNReal ((keyRun (t κ) false P) true).toNNReal ≤ 0
    rw [keyRun_true_apply_true_eq (hA P hP) hq, nndist_self]
  · exact Game.advantage_le_one _ _

end Cslib.Crypto.Protocols.SecretSharing.BlundoKPS
