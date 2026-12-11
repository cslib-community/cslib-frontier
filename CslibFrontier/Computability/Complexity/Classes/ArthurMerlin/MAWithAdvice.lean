/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.BoundedPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PrefixLocality
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# `PromiseMA` and input-length-clocked `MAWithAdvice`

Defines promise Merlin–Arthur (`PromiseMA`) and exact-length semantic advice for Merlin–Arthur
(`MAWithAdvice`) [Santhanam2009], clocking proof length, coin length, and verifier time/space
strictly in `poly(|x|)` via `encMAWithAdviceInput` (delimited `(x, y ++ r)` before unframed
advice `a`), together with exact zero-advice recovery (`MAWithAdvice_zero_eq_MA`) and
superpolynomial dummy-advice non-inflation (`mem_MA_of_zeroAdvice_superpoly`,
`mem_P_of_det_zeroAdvice_superpoly`).

**Model boundary for superpolynomial `length`:** Because `encMAWithAdviceInput` places `(x, yr)`
sequentially before `a` on the multi-tape input tape and clocks the machine in `t(|(x, yr)|)`
independent of `|a|`, prefix locality (`adviceVerifier_eq_take_of_time_le`) forces every verifier
in `MAWithAdvice length` to inspect at most a `poly(|x|)`-bit prefix of `adv |x|` — even for
arbitrary high-entropy advice. Consequently, `MAWithAdvice length` faithfully models
[Santhanam2009] Section 2 for `PolynomiallyBounded length` (including `MA/1` and `MA/poly`),
whereas for superpolynomial `length` (e.g., `2 ^ n`) it collapses to `MA/poly` rather than
random-access `MA/exp`.

## Main definitions

* `Cslib.Complexity.PromiseProblem.IsMerlinArthurVerifier`, `Cslib.Complexity.PromiseMA`:
  promise Merlin–Arthur verifiers and class.
* `Cslib.Complexity.encMAWithAdviceInput`: framed `(x, yr)` paired before unframed advice `a`.
* `Cslib.Complexity.IsMerlinArthurAdviceVerifier`, `Cslib.Complexity.MAWithAdvice`: exact-length
  semantic advice for Merlin–Arthur clocked strictly in `poly(|(x, yr)|)`.

## Main results

* `Cslib.Complexity.ofSet_mem_PromiseMA_iff`,
  `Cslib.Complexity.promiseClass_MA_subset_PromiseMA`: embeddings of total `MA` into `PromiseMA`.
* `Cslib.Complexity.MA_subset_MAWithAdvice`, `Cslib.Complexity.MAWithAdvice_zero_eq_MA`,
  `Cslib.Complexity.PWithAdvice_subset_MAWithAdvice`: basic inclusions and zero-advice recovery.
* `Cslib.Complexity.mem_MA_of_zeroAdvice_superpoly`,
  `Cslib.Complexity.mem_P_of_det_zeroAdvice_superpoly`: superpolynomial zero-information dummy
  advice does not inflate `MA` (or deterministic `P`).

## References

* [R. Santhanam, *Circuit Lower Bounds for Merlin–Arthur Classes*, SICOMP 2009][Santhanam2009],
  Section 2.
-/

public section

namespace Cslib.Complexity

open Cslib Finset Polynomial
open _root_.Turing.MultiTapeTM

/-! ### 1. `PromiseMA` and `MAWithAdvice` -/

section PromiseMA

variable {α : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α} {A : Set α}

/-- `V` is a Merlin–Arthur verifier for the promise problem `Q`, with proofs of length `q` and
random strings of length `p`, evaluated at the length of the encoded instance: on yes-instances
some proof makes at least two thirds of the random strings accept; on no-instances every proof
makes at least two thirds of the random strings reject. Nothing is required outside the promise. -/
@[expose] def PromiseProblem.IsMerlinArthurVerifier (enc : α ↪ List Bool) (q p : Polynomial ℕ)
    (V : α × List Bool → Bool) (Q : PromiseProblem α) : Prop :=
  ∀ a, (a ∈ Q.yes → ∃ y : Fin (q.eval (enc a).length) → Bool,
      BoundedErrorAt enc p (fun z => V (z.1, List.ofFn y ++ z.2)) a true) ∧
    (a ∈ Q.no → ∀ y : Fin (q.eval (enc a).length) → Bool,
      BoundedErrorAt enc p (fun z => V (z.1, List.ofFn y ++ z.2)) a false)

/-- **Promise Merlin–Arthur (`PromiseMA`)** [Santhanam][Santhanam2009]: the promise problems with
polynomial-time Merlin–Arthur verifiers whose completeness and soundness conditions are imposed
only on `Q.yes` and `Q.no`. -/
@[expose] def PromiseMA (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (q p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧ Q.IsMerlinArthurVerifier enc q p V}

theorem mem_PromiseMA_iff : Q ∈ PromiseMA enc ↔
    ∃ (q p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime V (encProd enc encBits) encBool ∧ Q.IsMerlinArthurVerifier enc q p V :=
  Iff.rfl

/-- A decision problem, viewed as a promise problem via `PromiseProblem.ofSet`, lies in `PromiseMA`
if and only if it lies in `MA`. -/
@[simp] theorem ofSet_mem_PromiseMA_iff : PromiseProblem.ofSet A ∈ PromiseMA enc ↔ A ∈ MA enc :=
  Iff.rfl

/-- Every promise problem separated by a total `MA` problem lies in `PromiseMA`. -/
theorem promiseClass_MA_subset_PromiseMA : promiseClass (MA enc) ⊆ PromiseMA enc := by
  rintro Q ⟨B, ⟨q, p, V, hV, hB⟩, hyes, hno⟩
  exact ⟨q, p, V, hV, fun a => ⟨fun ha => (hB a).1 (hyes ha),
    fun ha => (hB a).2 (Set.disjoint_right.1 hno ha)⟩⟩

end PromiseMA

section MAWithAdvice

/-- Input encoding for advice-taking Merlin–Arthur verifiers `V ((x, yr), a)`: the framed pair
`(x, yr)` (input `x` framed before concatenated proof-and-coins `yr`) precedes the unframed advice
string `a`, so a machine clocked in `poly(|(x, yr)|)` accesses `(x, yr)` and any `poly(|x|)`
advice prefix in time independent of `a.length`. -/
abbrev encMAWithAdviceInput : (List Bool × List Bool) × List Bool ↪ List Bool :=
  encProd (encProd encBits encBits) encBits

/-- `V ((x, y ++ r), a)` is a Merlin–Arthur verifier with semantic advice `adv` for `L`: Merlin's
proof length `q.eval x.length` and Arthur's coin length `p.eval x.length` are evaluated strictly at
the input length `x.length` (never at `x.length + (adv x.length).length`), and completeness
(`≥ 2 / 3`) and soundness (`≥ 2 / 3` rejection for every proof) are required only on actual
advice-input pairs `(adv x.length, x)`. -/
@[expose] def IsMerlinArthurAdviceVerifier (adv : ℕ → List Bool) (q p : Polynomial ℕ)
    (V : (List Bool × List Bool) × List Bool → Bool) (L : Set (List Bool)) : Prop :=
  ∀ x : List Bool,
    (x ∈ L → ∃ y : Fin (q.eval x.length) → Bool,
        BoundedErrorAt encBits p
          (fun z => V ((z.1, List.ofFn y ++ z.2), adv z.1.length)) x true) ∧
      (x ∉ L → ∀ y : Fin (q.eval x.length) → Bool,
        BoundedErrorAt encBits p
          (fun z => V ((z.1, List.ofFn y ++ z.2), adv z.1.length)) x false)

/-- **Merlin–Arthur with exact-length semantic advice** `length : ℕ → ℕ`
([Santhanam][Santhanam2009], Section 2): a language `L` lies in `MAWithAdvice length` when there
exist an advice family `adv` with `(adv n).length = length n`, proof-length and coin-length
polynomials `q, p` evaluated strictly at `|x|`, and a deterministic verifier `V ((x, yr), a)`
computed on `encMAWithAdviceInput` in time and space polynomial in `|(x, yr)|` (hence strictly
`poly(|x|)` on every valid `|yr| = q(|x|) + p(|x|)`, completely independent of `length |x|`),
satisfying completeness and soundness on actual advice-input pairs `(adv |x|, x)`.

**Sequential-tape model boundary:** Because `encMAWithAdviceInput` places `(x, yr)` sequentially
before `a` and clocks the multi-tape machine in `t(|(x, yr)|)` independent of `|a|`, every verifier
can read only a `poly(|x|)`-bit prefix of `adv |x|` (even for arbitrary high-entropy advice). Thus
`MAWithAdvice length` faithfully models [Santhanam2009] Section 2 for `PolynomiallyBounded length`
(every polynomially bounded advice string is readable in full), while for superpolynomial `length`
(e.g. `2 ^ n`) it collapses to `MA/poly` rather than random-access `MA/exp` (in particular,
superpolynomial zero-information dummy advice cannot inflate `MA`, as witnessed by
`mem_MA_of_zeroAdvice_superpoly`). -/
@[expose] def MAWithAdvice (length : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ adv : ℕ → List Bool, (∀ n, (adv n).length = length n) ∧
    ∃ (q p : Polynomial ℕ) (V : (List Bool × List Bool) × List Bool → Bool)
      (t s : ℕ → ℕ), PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      ComputableInTimeAndSpace V encMAWithAdviceInput encBool
        (fun z => t (encProd encBits encBits z.1).length)
        (fun z => s (encProd encBits encBits z.1).length) ∧
      IsMerlinArthurAdviceVerifier adv q p V L}

/-- Composing an advice verifier clocked in `|(x, yr)|` with a polynomial-time advice generator
`g : List Bool × List Bool → List Bool` produces a polynomial-time verifier on `(x, yr)`. -/
private theorem computableInPolyTime_of_advice_comp
    {V : (List Bool × List Bool) × List Bool → Bool} {t s : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hV : ComputableInTimeAndSpace V encMAWithAdviceInput encBool
      (fun z => t (encProd encBits encBits z.1).length)
      (fun z => s (encProd encBits encBits z.1).length))
    {g : List Bool × List Bool → List Bool}
    (hg : ComputableInPolyTime g (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun z => V (z, g z)) (encProd encBits encBits) encBool := by
  have hpair : ComputableInPolyTime (fun z => (z, g z))
      (encProd encBits encBits) encMAWithAdviceInput :=
    ComputableInPolyTime.id'.prod hg
  obtain ⟨Tg, Sg, hTg, hSg, hO_g⟩ := hpair.exists_computableInO
  have hO_V : ComputableInO V encMAWithAdviceInput encBool
      (fun z => t (encProd encBits encBits z.1).length)
      (fun z => s (encProd encBits encBits z.1).length) :=
    ⟨1, hV.mono (fun _ => by dsimp only; omega) (fun _ => by dsimp only; omega), fun _ => by simp⟩
  obtain ⟨c, hcomp, -⟩ := hO_V.comp hO_g
  obtain ⟨cTg, dTg, hTg_le⟩ := hTg.exists_le
  obtain ⟨cSg, dSg, hSg_le⟩ := hSg.exists_le
  obtain ⟨ct, dt, ht_le⟩ := polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs, ds, hs_le⟩ := polynomiallyBounded_iff_le.mp hs
  refine ⟨fun n => c * (cTg * (n + 1) ^ dTg + ct * (n + 1) ^ dt + 1),
    fun n => c * (cSg * (n + 1) ^ dSg + cs * (n + 1) ^ ds + 1),
    by fun_prop, by fun_prop, hcomp.mono (fun z => ?_) (fun z => ?_)⟩
  · dsimp only
    exact Nat.mul_le_mul_left c (by
      have h1 := hTg_le z
      have h2 := ht_le (encProd encBits encBits z).length
      omega)
  · dsimp only
    exact Nat.mul_le_mul_left c (by
      have h1 := hSg_le z
      have h2 := hs_le (encProd encBits encBits z).length
      omega)

/-- Prefix locality for a deterministic advice verifier clocked in `|(x, yr)|`: if the machine
halts within `T` steps on `encMAWithAdviceInput (z, a)` and `T ≤ m`, then
`V (z, a.take m) = V (z, a)`. -/
private theorem adviceVerifier_eq_take_of_time_le
    {V : (List Bool × List Bool) × List Bool → Bool} {t s : ℕ → ℕ}
    (hV : ComputableInTimeAndSpace V encMAWithAdviceInput encBool
      (fun z => t (encProd encBits encBits z.1).length)
      (fun z => s (encProd encBits encBits z.1).length))
    (z : List Bool × List Bool) (a : List Bool) {m : ℕ}
    (hm : t (encProd encBits encBits z).length ≤ m) :
    V (z, a.take m) = V (z, a) := by
  obtain ⟨k, State, _, tm, htm⟩ := hV
  let M : _root_.Turing.MultiTapePTM k Bool State := _root_.Turing.MultiTapePTM.ofDeterministic tm
  set T := t (encProd encBits encBits z).length
  have h1 := (htm (z, a)).runFrom_of_le (le_refl T)
  have h2 := (htm (z, a.take m)).runFrom_of_le (le_refl T)
  have heq := M.runClosed_append_take_of_le hm (delimit (encProd encBits encBits z)) a
  have heval := congrArg Cslib.ProbComp.eval heq
  change Cslib.ProbComp.eval (M.runClosed T (encMAWithAdviceInput (z, a.take m))) =
    Cslib.ProbComp.eval (M.runClosed T (encMAWithAdviceInput (z, a))) at heval
  rw [_root_.Turing.MultiTapePTM.eval_runClosed_ofDeterministic, h2.2,
    _root_.Turing.MultiTapePTM.eval_runClosed_ofDeterministic, h1.2] at heval
  have hsupp := congrArg PMF.support heval
  simp only [PMF.support_pure, Set.singleton_eq_singleton_iff] at hsupp
  exact encBool.injective hsupp

/-- Overriding a unary polynomial-time function on finitely many inputs `< N` remains unary
polynomial-time. -/
private theorem computableInPolyTime_override_lt (f g : ℕ → ℕ)
    (hg : ComputableInPolyTime g encUnary encUnary) :
    ∀ N : ℕ, ComputableInPolyTime (fun n => if n < N then f n else g n) encUnary encUnary
  | 0 => by simpa only [Nat.not_lt_zero, ↓reduceIte] using hg
  | N + 1 => by
    have ih := computableInPolyTime_override_lt f g hg N
    have heq : (fun n => if n < N + 1 then f n else g n) =
        (fun n => if decide (n = N) then f N else if n < N then f n else g n) := by
      funext n
      by_cases hlt : n < N
      · have hne : n ≠ N := by omega
        have hlt' : n < N + 1 := by omega
        simp only [hlt, hne, hlt', decide_false, Bool.false_eq_true, ↓reduceIte]
      · by_cases hEq : n = N
        · subst hEq
          simp only [Nat.lt_succ_self, decide_true, ↓reduceIte]
        · have hnot : ¬ n < N + 1 := by omega
          simp only [hlt, hEq, hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [heq]
    exact (ComputableInPolyTime.decide_eq' .id' (.const N)).ite' (.const (f N)) ih

/-- Ignoring advice embeds `MA` into `MAWithAdvice length` for every length function. -/
theorem MA_subset_MAWithAdvice (length : ℕ → ℕ) : MA encBits ⊆ MAWithAdvice length := by
  rintro L ⟨q, p, V, hV, hL⟩
  let V' : (List Bool × List Bool) × List Bool → Bool := fun z => V z.1
  have hV'_poly : ComputableInPolyTime V' encMAWithAdviceInput encBool :=
    hV.comp (ComputableInPolyTime.fst _ _)
  obtain ⟨k, State, hfin, tm, t, s, ht, hs, htm⟩ :=
    computableInTimeAndSpace_boundedPrefix (encA := encProd encBits encBits) (encB := encBool)
      (cap := fun _ => 0) (.const 0) hV'_poly (fun _ _ => rfl)
  exact ⟨fun n => List.replicate (length n) false, fun _ => List.length_replicate,
    q, p, V', t, s, ht, hs, ⟨k, State, hfin, tm, htm⟩, hL⟩

/-- Constant-verdict `BoundedErrorAt encBits`: if `f (w, r) = b` for all `r`, then
`BoundedErrorAt` holds. -/
private theorem boundedErrorAt_of_forall_eq {p : Polynomial ℕ} {f : List Bool × List Bool → Bool}
    {w : List Bool} {b : Bool}
    (h : ∀ r : Fin (p.eval w.length) → Bool, f (w, List.ofFn r) = b) :
    BoundedErrorAt encBits p f w b := by
  dsimp only [BoundedErrorAt]
  have hflt : (univ.filter fun r : Fin (p.eval (encBits w).length) → Bool =>
      f (w, List.ofFn r) = b) = univ :=
    filter_true_of_mem fun r _ => h r
  rw [hflt, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Zero-support refutation for `BoundedErrorAt encBits`: if `f (w, r) ≠ b` for all `r`,
`BoundedErrorAt` is impossible. -/
private theorem not_boundedErrorAt_of_forall_ne {p : Polynomial ℕ}
    {f : List Bool × List Bool → Bool} {w : List Bool} {b : Bool}
    (h : ∀ r : Fin (p.eval w.length) → Bool, f (w, List.ofFn r) ≠ b) :
    ¬ BoundedErrorAt encBits p f w b := by
  intro hb
  dsimp only [BoundedErrorAt] at hb
  have hempty : (univ.filter fun r : Fin (p.eval (encBits w).length) → Bool =>
      f (w, List.ofFn r) = b) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun r _ => h r
  rw [hempty, Finset.card_empty] at hb
  have hpos : 0 < 2 ^ p.eval (encBits w).length := Nat.pos_of_ne_zero (by positivity)
  omega

private theorem ofFn_eq_nil_of_eq_zero {m : ℕ} (hm : m = 0) (f : Fin m → Bool) :
    List.ofFn f = [] :=
  List.length_eq_zero_iff.mp (by rw [List.length_ofFn, hm])

/-- Zero-length semantic advice recovers ordinary `MA` on bit strings. -/
theorem MAWithAdvice_zero_eq_MA : MAWithAdvice (fun _ => 0) = MA encBits := by
  ext L
  refine ⟨?_, fun hL => MA_subset_MAWithAdvice (fun _ => 0) hL⟩
  rintro ⟨adv, hadv, q, p, V, t, s, ht, hs, hV, hMA⟩
  refine ⟨q, p, fun z => V (z, []),
    computableInPolyTime_of_advice_comp ht hs hV (.const []), fun w => ?_⟩
  have hnil : adv w.length = [] := List.length_eq_zero_iff.mp (hadv w.length)
  obtain ⟨hyes, hno⟩ := hMA w
  refine ⟨fun hw => ?_, fun hw y => ?_⟩
  · obtain ⟨y, hy⟩ := hyes hw
    exact ⟨y, hy.congr fun _ => by simp only [hnil]; rfl⟩
  · exact (hno hw y).congr fun _ => by simp only [hnil]; rfl

/-- Deterministic polynomial time with polynomially bounded exact-length advice lies in
`MAWithAdvice`. The `PolynomiallyBounded length` hypothesis is necessary because `PWithAdvice`
clocks in `poly(|x| + length |x|)` (Goldreich Draft Def. 3.5), whereas `MAWithAdvice` clocks
strictly in `poly(|x|)`. -/
theorem PWithAdvice_subset_MAWithAdvice {length : ℕ → ℕ} (hlen : PolynomiallyBounded length) :
    PWithAdvice length ⊆ MAWithAdvice length := by
  rintro L ⟨adv, hadv, A, ⟨v, hv, hvA⟩, hL⟩
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hlen
  let cap : List Bool × List Bool → ℕ := fun z => c * (z.1.length + 1) ^ d
  have hcap : ComputableInPolyTime cap (encProd encBits encBits) encUnary := by
    have _ : ComputableInPolyTime (fun m : ℕ => m ^ d) encUnary encUnary :=
      ComputableInPolyTime.unary_pow d
    realize_ppt [cap]
  let V' : (List Bool × List Bool) × List Bool → Bool :=
    fun z => v (z.2.take (cap z.1 + 1), z.1.1)
  have hV'_poly : ComputableInPolyTime V' encMAWithAdviceInput encBool := by realize_ppt [V']
  obtain ⟨k, State, hfin, tm, t, s, ht, hs, htm⟩ :=
    computableInTimeAndSpace_boundedPrefix (encA := encProd encBits encBits) (encB := encBool)
      hcap hV'_poly fun z raw => by
        simp only [V', List.take_take, Nat.min_self]
  refine ⟨adv, hadv, 0, 0, V', t, s, ht, hs, ⟨k, State, hfin, tm, htm⟩, fun x => ?_⟩
  have htake_eq : (adv x.length).take (cap (x, []) + 1) = adv x.length := by
    apply List.take_of_length_le
    rw [hadv x.length]
    exact (hcd x.length).trans (Nat.le_succ _)
  have hV'_eval : V' ((x, []), adv x.length) = v (adv x.length, x) := by
    simp only [V', htake_eq]
  constructor
  · intro hxL
    refine ⟨fun i => False.elim (by simpa using i.isLt), ?_⟩
    have hvtrue : v (adv x.length, x) = true := (hvA (adv x.length, x)).1 ((hL x).1 hxL)
    exact boundedErrorAt_of_forall_eq fun r => by
      dsimp only
      rw [ofFn_eq_nil_of_eq_zero (by simp), ofFn_eq_nil_of_eq_zero (by simp),
        List.nil_append, hV'_eval, hvtrue]
  · intro hxL y
    have hvfalse : v (adv x.length, x) = false :=
      Bool.eq_false_iff.2 fun h => hxL ((hL x).2 ((hvA (adv x.length, x)).2 h))
    exact boundedErrorAt_of_forall_eq fun r => by
      dsimp only
      rw [ofFn_eq_nil_of_eq_zero (by simp), ofFn_eq_nil_of_eq_zero (by simp),
        List.nil_append, hV'_eval, hvfalse]

/-- Given an advice verifier `V` clocked in polynomial time `t(|(x, yr)|)` and a superpolynomial
advice length `length`, produces a polynomial-time advice generator `g` whose output agrees with
`List.replicate (length |x|) false` on every `(x, yr)` with `|yr| = bound.eval |x|`. -/
private theorem exists_polyTime_zeroAdvice_cap {length : ℕ → ℕ}
    (hsuper : ∀ P : ℕ → ℕ, PolynomiallyBounded P → ∃ N, ∀ n ≥ N, P n ≤ length n)
    (bound : Polynomial ℕ)
    {V : (List Bool × List Bool) × List Bool → Bool} {t s : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hV : ComputableInTimeAndSpace V encMAWithAdviceInput encBool
      (fun z => t (encProd encBits encBits z.1).length)
      (fun z => s (encProd encBits encBits z.1).length)) :
    ∃ g : List Bool × List Bool → List Bool,
      ComputableInPolyTime (fun z => V (z, g z)) (encProd encBits encBits) encBool ∧
      ∀ x yr : List Bool, yr.length = bound.eval x.length →
        V ((x, yr), List.replicate (length x.length) false) = V ((x, yr), g (x, yr)) := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp ht
  let Bpoly : Polynomial ℕ :=
    Polynomial.C c * (Polynomial.C 2 * Polynomial.X + 1 + bound + 1) ^ d
  have hBpoly_eval (n : ℕ) : Bpoly.eval n = c * (2 * n + 1 + bound.eval n + 1) ^ d := by
    simp [Bpoly]
  obtain ⟨N, hN⟩ := hsuper Bpoly.eval (PolynomiallyBounded.polynomial_eval Bpoly)
  let capLen : ℕ → ℕ := fun n => if n < N then length n else Bpoly.eval n
  have hcapLen : ComputableInPolyTime capLen encUnary encUnary :=
    computableInPolyTime_override_lt length Bpoly.eval (ComputableInPolyTime.unary_eval Bpoly) N
  let g : List Bool × List Bool → List Bool := fun z => List.replicate (capLen z.1.length) false
  have hg : ComputableInPolyTime g (encProd encBits encBits) encBits := by realize_ppt [g]
  refine ⟨g, computableInPolyTime_of_advice_comp ht hs hV hg, fun x yr hyr => ?_⟩
  dsimp only [g, capLen]
  split_ifs with hxlt
  · rfl
  · have hge : Bpoly.eval x.length ≤ length x.length := hN x.length (Nat.le_of_not_lt hxlt)
    have htake : (List.replicate (length x.length) false).take (Bpoly.eval x.length) =
        List.replicate (Bpoly.eval x.length) false := by
      rw [List.take_replicate, Nat.min_eq_left hge]
    rw [← htake]
    refine (adviceVerifier_eq_take_of_time_le hV (x, yr) _ ?_).symm
    have hlen : (encProd encBits encBits (x, yr)).length =
        2 * x.length + 1 + bound.eval x.length := by
      simp only [length_encProd, encBits_apply, hyr]
    rw [hlen, hBpoly_eval]
    exact hcd _

/-- **No superpolynomial dummy-advice inflation**: if a language `L` is witnessed in
`MAWithAdvice length` using zero-information dummy advice `fun n => List.replicate (length n) false`
for any superpolynomial `length` (eventually dominating every polynomial), then `L ∈ MA encBits`.
This rules out the pair-length clocking defect in which dummy quasipolynomial
advice would inflate `MA` to `MAQP ⊇ DTIME(2^{O(log² n)})`. -/
theorem mem_MA_of_zeroAdvice_superpoly {length : ℕ → ℕ} {L : Set (List Bool)}
    (hsuper : ∀ P : ℕ → ℕ, PolynomiallyBounded P → ∃ N, ∀ n ≥ N, P n ≤ length n)
    (q p : Polynomial ℕ) (V : (List Bool × List Bool) × List Bool → Bool)
    (t s : ℕ → ℕ) (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hV : ComputableInTimeAndSpace V encMAWithAdviceInput encBool
      (fun z => t (encProd encBits encBits z.1).length)
      (fun z => s (encProd encBits encBits z.1).length))
    (hMA : IsMerlinArthurAdviceVerifier (fun n => List.replicate (length n) false) q p V L) :
    L ∈ MA encBits := by
  obtain ⟨g, hVg, hagree⟩ := exists_polyTime_zeroAdvice_cap hsuper (q + p) ht hs hV
  refine ⟨q, p, fun z => V (z, g z), hVg, fun x => ?_⟩
  constructor
  · intro hxL
    obtain ⟨y, hy⟩ := (hMA x).1 hxL
    exact ⟨y, hy.congr fun r => hagree x (List.ofFn y ++ List.ofFn r)
      (by rw [List.length_append, List.length_ofFn, List.length_ofFn, Polynomial.eval_add]; rfl)⟩
  · intro hxL y
    exact ((hMA x).2 hxL y).congr fun r => hagree x (List.ofFn y ++ List.ofFn r)
      (by rw [List.length_append, List.length_ofFn, List.length_ofFn, Polynomial.eval_add]; rfl)

/-- Deterministic specialization (`q = 0`, `p = 0`) of `mem_MA_of_zeroAdvice_superpoly`: any
language decided by a `0`-proof, `0`-coin `MAWithAdvice length` verifier using zero-information
superpolynomial dummy advice lies in `P encBits`. -/
theorem mem_P_of_det_zeroAdvice_superpoly {length : ℕ → ℕ} {L : Set (List Bool)}
    (hsuper : ∀ P : ℕ → ℕ, PolynomiallyBounded P → ∃ N, ∀ n ≥ N, P n ≤ length n)
    (V : (List Bool × List Bool) × List Bool → Bool)
    (t s : ℕ → ℕ) (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hV : ComputableInTimeAndSpace V encMAWithAdviceInput encBool
      (fun z => t (encProd encBits encBits z.1).length)
      (fun z => s (encProd encBits encBits z.1).length))
    (hMA : IsMerlinArthurAdviceVerifier (fun n => List.replicate (length n) false) 0 0 V L) :
    L ∈ P encBits := by
  obtain ⟨g, hVg, hagree⟩ := exists_polyTime_zeroAdvice_cap hsuper 0 ht hs hV
  have hV0 : ComputableInPolyTime (fun x : List Bool => V ((x, []), g (x, []))) encBits encBool :=
    hVg.comp (ComputableInPolyTime.id'.prod (.const []))
  refine ⟨fun x => V ((x, []), g (x, [])), hV0, fun x => ?_⟩
  dsimp only
  rw [← hagree x [] (by simp)]
  constructor
  · intro hxL
    obtain ⟨y, hy⟩ := (hMA x).1 hxL
    by_contra hfalse
    have hbf : V ((x, []), List.replicate (length x.length) false) = false :=
      Bool.eq_false_iff.2 hfalse
    exact not_boundedErrorAt_of_forall_ne (fun r => by
      dsimp only
      rw [ofFn_eq_nil_of_eq_zero (by simp), ofFn_eq_nil_of_eq_zero (by simp),
        List.nil_append, hbf]
      decide) hy
  · intro htrue
    by_contra hxL
    have hy := (hMA x).2 hxL (fun i => False.elim (by simpa using i.isLt))
    exact not_boundedErrorAt_of_forall_ne (fun r => by
      dsimp only
      rw [ofFn_eq_nil_of_eq_zero (by simp), ofFn_eq_nil_of_eq_zero (by simp),
        List.nil_append, htrue]
      decide) hy

end MAWithAdvice

end Cslib.Complexity
