/-
Copyright (c) 2026 Matthew Doty, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
import CslibFrontier.Tactic.LinarithCast

/-!
# Core one-port immittance, band bounds, and verification

Core rational immittance type (`Cslib.Electrical.Immittance`), evaluation along the imaginary axis
(`Immittance.parts_eval`), rectangular and modulus bounds (`Cslib.Electrical.ImmittanceBounds`), the
polynomial Sturm band check (`Immittance.checkOn`, `Immittance.encloses_of_checkOn`), and violation
witnesses (`Immittance.verdict`, `Immittance.verdict_holds`).

Re-exported by `CslibFrontier.Languages.Electrical.PortImmittance`.
-/

public section

open Polynomial Complex Cslib.LinearAlgebra Cslib.RealRoot

namespace Cslib.Electrical

/-- A one-port **immittance** (an impedance or an admittance) as an exact rational function of `s`,
`num (s) / den (s)`, with rational coefficient lists, the constant coefficient first. -/
structure Immittance where
  /-- The numerator's coefficients. -/
  num : List ℚ
  /-- The denominator's coefficients. -/
  den : List ℚ

namespace Immittance

/-- The value `num (s) / den (s)`; it is the junk value `0` where `den (s) = 0`. -/
noncomputable def eval (F : Immittance) (s : ℂ) : ℂ :=
  aeval s (ofCoeffList F.num) / aeval s (ofCoeffList F.den)

/-- The value as the quotient of the numerator and denominator polynomials at `s`. -/
theorem eval_def (F : Immittance) (s : ℂ) :
    F.eval s = aeval s (ofCoeffList F.num) / aeval s (ofCoeffList F.den) := by
  rw [eval]

/-- The sum, for series impedances or parallel admittances:
`(num₁ den₂ + num₂ den₁) / (den₁ den₂)`. -/
instance : Add Immittance where
  add F G := ⟨CoeffList.add (CoeffList.mul F.num G.den) (CoeffList.mul G.num F.den),
    CoeffList.mul F.den G.den⟩

/-- The reciprocal `den / num`, from an impedance to the admittance or back. -/
instance : Inv Immittance where
  inv F := ⟨F.den, F.num⟩

private theorem add_num (F G : Immittance) :
    (F + G).num = CoeffList.add (CoeffList.mul F.num G.den) (CoeffList.mul G.num F.den) := rfl

/-- The denominator of `F + G` is the coefficient-list product `CoeffList.mul F.den G.den`. -/
theorem add_den (F G : Immittance) : (F + G).den = CoeffList.mul F.den G.den := rfl

@[simp] theorem inv_num (F : Immittance) : F⁻¹.num = F.den := rfl

@[simp] theorem inv_den (F : Immittance) : F⁻¹.den = F.num := rfl

/-- The value of the reciprocal is the reciprocal of the value, at every `s`. -/
theorem eval_inv (F : Immittance) (s : ℂ) : F⁻¹.eval s = (F.eval s)⁻¹ := by
  simp [eval, inv_div]

/-- The value of a sum is the sum of the values where both denominators are nonzero. -/
theorem eval_add {F G : Immittance} {s : ℂ} (hF : aeval s (ofCoeffList F.den) ≠ 0)
    (hG : aeval s (ofCoeffList G.den) ≠ 0) : (F + G).eval s = F.eval s + G.eval s := by
  simp only [eval, add_num, add_den, CoeffList.ofCoeffList_add, CoeffList.ofCoeffList_mul, map_add,
    map_mul]
  field_simp

/-- **Same value.** Whether the cross products `num₁ den₂` and `num₂ den₁` have the same
coefficients, so that `F` and `G` are the same rational function. -/
@[expose] def sameAs (F G : Immittance) : Bool :=
  decide (CoeffList.mul F.num G.den = CoeffList.mul G.num F.den)

/-- Immittances with the same value (`sameAs`) agree wherever both denominators are nonzero. -/
theorem eval_eq_of_sameAs {F G : Immittance} (h : F.sameAs G = true) {s : ℂ}
    (hF : aeval s (ofCoeffList F.den) ≠ 0) (hG : aeval s (ofCoeffList G.den) ≠ 0) :
    F.eval s = G.eval s := by
  have h' := congrArg (fun l => aeval s (ofCoeffList l)) (of_decide_eq_true h)
  simp only [CoeffList.ofCoeffList_mul, map_mul] at h'
  rw [eval, eval, div_eq_div_iff hF hG]
  exact h'

/-! ### Real part, imaginary part and modulus on the imaginary axis -/

/-- The numerator of the real part, in `u = ω²`: `Re F (i ω) = reNum (ω²) / absDen (ω²)`, the real
part of `num (i ω) * conj (den (i ω))` (`Cslib.LinearAlgebra.mulConjParts`). -/
@[expose] def reNum (F : Immittance) : List ℚ := (mulConjParts F.num F.den).1

/-- The numerator of the imaginary part over `ω`, in `u = ω²`:
`Im F (i ω) = ω imNum (ω²) / absDen (ω²)` (`Cslib.LinearAlgebra.mulConjParts`). -/
@[expose] def imNum (F : Immittance) : List ℚ := (mulConjParts F.num F.den).2

/-- The numerator of the squared modulus, in `u = ω²`: `|num (i ω)|²`. -/
@[expose] def absNum (F : Immittance) : List ℚ := sqAbsImag F.num

/-- The common denominator, in `u = ω²`: `|den (i ω)|²`. -/
@[expose] def absDen (F : Immittance) : List ℚ := sqAbsImag F.den

private theorem div_parts (x y : ℂ) :
    (x / y).re = (x * (starRingEnd ℂ) y).re / normSq y ∧
      (x / y).im = (x * (starRingEnd ℂ) y).im / normSq y := by
  refine ⟨?_, ?_⟩
  · rw [div_re, mul_re, conj_re, conj_im]
    ring
  · rw [div_im, mul_im, conj_re, conj_im]
    ring

/-- **The parts at `i ω`.** For every real `ω`: `Re F (i ω) = reNum (ω²) / absDen (ω²)`,
`Im F (i ω) = ω imNum (ω²) / absDen (ω²)` and `|F (i ω)|² = absNum (ω²) / absDen (ω²)`, with
`absDen (ω²) = |den (i ω)|²`. -/
theorem parts_eval (F : Immittance) (ω : ℝ) :
    (F.eval (ω * I)).re = aeval (ω ^ 2) (ofCoeffList F.reNum) /
        aeval (ω ^ 2) (ofCoeffList F.absDen) ∧
      (F.eval (ω * I)).im = ω * aeval (ω ^ 2) (ofCoeffList F.imNum) /
        aeval (ω ^ 2) (ofCoeffList F.absDen) ∧
      ‖F.eval (ω * I)‖ ^ 2 = aeval (ω ^ 2) (ofCoeffList F.absNum) /
        aeval (ω ^ 2) (ofCoeffList F.absDen) ∧
      aeval (ω ^ 2) (ofCoeffList F.absDen) = normSq (aeval ((ω : ℂ) * I) (ofCoeffList F.den)) := by
  have hQ : aeval (ω ^ 2) (ofCoeffList F.absDen) =
      normSq (aeval ((ω : ℂ) * I) (ofCoeffList F.den)) := by
    rw [absDen, normSq_aeval]
  have hm := aeval_mul_conj F.num F.den ω
  refine ⟨?_, ?_, ?_, hQ⟩
  · rw [eval, (div_parts _ _).1, hm, hQ, reNum]
    congr 1
    simp
  · rw [eval, (div_parts _ _).2, hm, hQ, imNum]
    congr 1
    simp
  · rw [eval, Complex.sq_norm, normSq_div, normSq_aeval, normSq_aeval]
    rfl

/-! ### Bounds and the band check -/

end Immittance

/-- **Bounds on an immittance value** `z`: optional lower and upper bounds on `Re z` (resistance
or conductance), `Im z` (reactance or susceptance) and `‖z‖`; `none` is no bound. -/
structure ImmittanceBounds where
  /-- A lower bound on the real part. -/
  reLo : Option ℚ := none
  /-- An upper bound on the real part. -/
  reHi : Option ℚ := none
  /-- A lower bound on the imaginary part. -/
  imLo : Option ℚ := none
  /-- An upper bound on the imaginary part. -/
  imHi : Option ℚ := none
  /-- A lower bound on the modulus. -/
  absLo : Option ℚ := none
  /-- An upper bound on the modulus. -/
  absHi : Option ℚ := none
  deriving DecidableEq, Repr

namespace ImmittanceBounds

/-- `z` satisfies every bound of `E`. -/
@[expose] def Holds (E : ImmittanceBounds) (z : ℂ) : Prop :=
  (∀ a ∈ E.reLo, (a : ℝ) ≤ z.re) ∧ (∀ b ∈ E.reHi, z.re ≤ b) ∧
    (∀ a ∈ E.imLo, (a : ℝ) ≤ z.im) ∧ (∀ b ∈ E.imHi, z.im ≤ b) ∧
    (∀ a ∈ E.absLo, (a : ℝ) ≤ ‖z‖) ∧ (∀ b ∈ E.absHi, ‖z‖ ≤ b)

/-- Whether the exact values `re`, `im` and `sq` of the real part, the imaginary part and the
squared modulus of a value break a bound of `E`. -/
@[expose] def violated (E : ImmittanceBounds) (re im sq : ℚ) : Bool :=
  E.reLo.any (fun a => decide (re < a)) || E.reHi.any (fun b => decide (b < re)) ||
    E.imLo.any (fun a => decide (im < a)) || E.imHi.any (fun b => decide (b < im)) ||
    E.absLo.any (fun a => decide (0 ≤ a ∧ sq < a * a)) ||
    E.absHi.any (fun b => decide (b < 0 ∨ b * b < sq))

/-- A value whose parts break a bound (`violated`) does not satisfy the bounds. -/
theorem not_holds_of_violated {E : ImmittanceBounds} {re im sq : ℚ}
    (h : E.violated re im sq = true) {z : ℂ} (hre : z.re = re) (him : z.im = im)
    (hsq : ‖z‖ ^ 2 = sq) : ¬ E.Holds z := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  simp only [violated, Bool.or_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  rcases h with ((((⟨a, ha, h⟩ | ⟨a, ha, h⟩) | ⟨a, ha, h⟩) | ⟨a, ha, h⟩) | ⟨a, ha, h⟩) |
    ⟨a, ha, h⟩
  · cast_linarith only [h1 a ha, hre, h]
  · cast_linarith only [h2 a ha, hre, h]
  · cast_linarith only [h3 a ha, him, h]
  · cast_linarith only [h4 a ha, him, h]
  · cast_nlinarith only [h5 a ha, hsq, h.1, h.2]
  · rcases h with h | h
    · cast_linarith only [h6 a ha, h, norm_nonneg z]
    · cast_nlinarith only [h6 a ha, hsq, h, norm_nonneg z]

end ImmittanceBounds

namespace Immittance

/-- **`F` encloses its value in `E` at `s`**: `den (s) ≠ 0`, so `F (s)` is a value of the rational
function, and it satisfies the bounds. -/
@[expose] def Encloses (F : Immittance) (E : ImmittanceBounds) (s : ℂ) : Prop :=
  aeval s (ofCoeffList F.den) ≠ 0 ∧ E.Holds (F.eval s)

/-- A polynomial that is empty (identically zero: the coefficient-list operations trim to `[]`) or
passes `nonnegOn` is nonnegative on the band. -/
private theorem nonneg_of_nonnegOrZero {cs : List ℚ} {a : ℚ} {hi : Option ℚ}
    (h : (cs.isEmpty || nonnegOn cs a hi) = true) {x : ℝ} (hx : x ∈ bandSet a hi) :
    0 ≤ aeval x (ofCoeffList cs) := by
  simp only [Bool.or_eq_true, List.isEmpty_iff] at h
  rcases h with rfl | h
  · simp
  · have := eval_nonneg_of_nonnegOn h hx
    rwa [eval_map_algebraMap] at this

private theorem le_of_nonnegOrZero_sub {p q : List ℚ} {a : ℚ} {hi : Option ℚ} {x : ℝ}
    (h : ((CoeffList.sub p q).isEmpty || nonnegOn (CoeffList.sub p q) a hi) = true)
    (hx : x ∈ bandSet a hi) :
    aeval x (ofCoeffList q) ≤ aeval x (ofCoeffList p) := by
  simpa only [CoeffList.ofCoeffList_sub, map_sub, sub_nonneg] using nonneg_of_nonnegOrZero h hx

private theorem le_div_of_nonnegOrZero {num den : List ℚ} {c a : ℚ} {hi : Option ℚ} {x : ℝ}
    (h : ((CoeffList.sub num (CoeffList.smul c den)).isEmpty ||
      nonnegOn (CoeffList.sub num (CoeffList.smul c den)) a hi) = true)
    (hx : x ∈ bandSet a hi) (hQ : 0 < aeval x (ofCoeffList den)) :
    (c : ℝ) ≤ aeval x (ofCoeffList num) / aeval x (ofCoeffList den) := by
  rw [le_div_iff₀ hQ]
  simpa only [CoeffList.ofCoeffList_smul, map_mul, aeval_C, eq_ratCast] using
    le_of_nonnegOrZero_sub h hx

private theorem div_le_of_nonnegOrZero {num den : List ℚ} {c a : ℚ} {hi : Option ℚ} {x : ℝ}
    (h : ((CoeffList.sub (CoeffList.smul c den) num).isEmpty ||
      nonnegOn (CoeffList.sub (CoeffList.smul c den) num) a hi) = true)
    (hx : x ∈ bandSet a hi) (hQ : 0 < aeval x (ofCoeffList den)) :
    aeval x (ofCoeffList num) / aeval x (ofCoeffList den) ≤ (c : ℝ) := by
  rw [div_le_iff₀ hQ]
  simpa only [CoeffList.ofCoeffList_smul, map_mul, aeval_C, eq_ratCast] using
    le_of_nonnegOrZero_sub h hx

/-- **The band check.** On the band `B` (with `0 ≤ B.lo`): `absDen` has no root, and each bound
of `E`, with the denominator cleared, is a polynomial nonnegative on the band or identically zero
(`nonnegOrZero`), in `u = ω²` for the real part and the modulus and in `ω` for the imaginary
part. -/
@[expose] def checkOn (F : Immittance) (B : FreqBand) (E : ImmittanceBounds) : Bool :=
  let nonnegOrZero (cs : List ℚ) (a : ℚ) (hi : Option ℚ) : Bool := cs.isEmpty || nonnegOn cs a hi
  decide (0 ≤ B.lo) && rootFreeOn F.absDen (B.lo * B.lo) B.sqHi &&
    E.reLo.all (fun c => nonnegOrZero (CoeffList.sub F.reNum (CoeffList.smul c F.absDen))
      (B.lo * B.lo) B.sqHi) &&
    E.reHi.all (fun c => nonnegOrZero (CoeffList.sub (CoeffList.smul c F.absDen) F.reNum)
      (B.lo * B.lo) B.sqHi) &&
    E.imLo.all (fun c => nonnegOrZero (CoeffList.sub (CoeffList.shift 1 (spreadSq F.imNum))
      (CoeffList.smul c (spreadSq F.absDen))) B.lo B.hi) &&
    E.imHi.all (fun c => nonnegOrZero (CoeffList.sub (CoeffList.smul c (spreadSq F.absDen))
      (CoeffList.shift 1 (spreadSq F.imNum))) B.lo B.hi) &&
    E.absLo.all (fun c => decide (0 ≤ c) && nonnegOrZero
      (CoeffList.sub F.absNum (CoeffList.smul (c * c) F.absDen)) (B.lo * B.lo) B.sqHi) &&
    E.absHi.all (fun c => decide (0 ≤ c) && nonnegOrZero
      (CoeffList.sub (CoeffList.smul (c * c) F.absDen) F.absNum) (B.lo * B.lo) B.sqHi)

/-- **Soundness of the band check**: at every `ω ≥ 0` of the band, `den (i ω) ≠ 0` and `F (i ω)`
satisfies the bounds. -/
theorem encloses_of_checkOn {F : Immittance} {B : FreqBand} {E : ImmittanceBounds}
    (h : F.checkOn B E = true) {ω : ℝ} (h0 : 0 ≤ ω) (hω : B.Mem ω) :
    F.Encloses E (ω * I) := by
  simp only [checkOn, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hlo, hQ⟩, hrl⟩, hrh⟩, hil⟩, hih⟩, hal⟩, hah⟩ := h
  have hu := FreqBand.sq_mem_bandSet hlo hω
  have hw := FreqBand.mem_bandSet h0 hω
  obtain ⟨hre, him, habs, hQd⟩ := F.parts_eval ω
  set Q := aeval (ω ^ 2) (ofCoeffList F.absDen)
  have hQne : Q ≠ 0 := by
    have := eval_ne_zero_of_rootFreeOn hQ hu
    rwa [eval_map_algebraMap] at this
  have hQpos : 0 < Q := lt_of_le_of_ne (hQd ▸ normSq_nonneg _) hQne.symm
  have hQω : 0 < aeval ω (ofCoeffList (spreadSq F.absDen)) := by
    simpa only [aeval_spreadSq] using hQpos
  have him' : (F.eval (ω * I)).im =
      aeval ω (ofCoeffList (CoeffList.shift 1 (spreadSq F.imNum))) /
        aeval ω (ofCoeffList (spreadSq F.absDen)) := by
    simpa only [CoeffList.ofCoeffList_shift, map_mul, aeval_X, pow_one, aeval_spreadSq] using him
  have hden : aeval ((ω : ℂ) * I) (ofCoeffList F.den) ≠ 0 :=
    fun h0' => hQne (by rw [hQd, h0', map_zero])
  refine ⟨hden, fun c hc => hre ▸ le_div_of_nonnegOrZero (hrl c hc) hu hQpos,
    fun c hc => hre ▸ div_le_of_nonnegOrZero (hrh c hc) hu hQpos,
    fun c hc => him' ▸ le_div_of_nonnegOrZero (hil c hc) hw hQω,
    fun c hc => him' ▸ div_le_of_nonnegOrZero (hih c hc) hw hQω, ?_, ?_⟩
  · intro c hc
    obtain ⟨hc0, hP⟩ := hal c hc
    exact (pow_le_pow_iff_left₀ (by exact_mod_cast hc0) (norm_nonneg _) two_ne_zero).1
      (by simpa only [habs, Rat.cast_mul, sq (c : ℝ)] using le_div_of_nonnegOrZero hP hu hQpos)
  · intro c hc
    obtain ⟨hc0, hP⟩ := hah c hc
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by exact_mod_cast hc0) two_ne_zero).1
      (by simpa only [habs, Rat.cast_mul, sq (c : ℝ)] using div_le_of_nonnegOrZero hP hu hQpos)

/-! ### Violation witnesses -/

/-- **Witness-point check**: `0 ≤ ω`, `ω` in the band, and `absDen (ω²) ≠ 0`, so that
`den (i ω) ≠ 0`. -/
@[expose] def pointOk (F : Immittance) (B : FreqBand) (ω : ℚ) : Bool :=
  decide (0 ≤ ω) && B.memRat ω && evalAt F.absDen (ω * ω) != 0

/-- The first sign sample (`witnessCandidates`) of the checked polynomials (`polys`, in `ω`)
that passes `pointOk` and at which the exact rational real part, imaginary part and squared
modulus of `F (i ω)` break a bound of `E`. -/
@[expose] def findWitness (F : Immittance) (B : FreqBand) (E : ImmittanceBounds)
    (polys : List (List ℚ)) : Option ℚ :=
  (polys.flatMap fun P => witnessCandidates P B).find? fun ω =>
    F.pointOk B ω && E.violated (evalAt F.reNum (ω * ω) / evalAt F.absDen (ω * ω))
      (ω * evalAt F.imNum (ω * ω) / evalAt F.absDen (ω * ω))
      (evalAt F.absNum (ω * ω) / evalAt F.absDen (ω * ω))

/-- The checked polynomials of `checkOn`, as polynomials in `ω`, where the search for a witness
looks for negative values. -/
@[expose] def checkedPolys (F : Immittance) (E : ImmittanceBounds) : List (List ℚ) :=
  let ωd := spreadSq F.absDen
  let ωi := CoeffList.shift 1 (spreadSq F.imNum)
  E.reLo.toList.map (fun c => spreadSq (CoeffList.sub F.reNum (CoeffList.smul c F.absDen))) ++
    E.reHi.toList.map (fun c => spreadSq (CoeffList.sub (CoeffList.smul c F.absDen) F.reNum)) ++
    E.imLo.toList.map (fun c => CoeffList.sub ωi (CoeffList.smul c ωd)) ++
    E.imHi.toList.map (fun c => CoeffList.sub (CoeffList.smul c ωd) ωi) ++
    E.absLo.toList.map (fun c =>
      spreadSq (CoeffList.sub F.absNum (CoeffList.smul (c * c) F.absDen))) ++
    E.absHi.toList.map (fun c =>
      spreadSq (CoeffList.sub (CoeffList.smul (c * c) F.absDen) F.absNum))

/-- **The verdict** of the bounds `E` for `F` on the band `B`: `proved` if `checkOn` accepts,
otherwise `violated ω` for a witness found by `findWitness`, otherwise `inconclusive`. -/
@[expose] def verdict (F : Immittance) (B : FreqBand) (E : ImmittanceBounds) : GainVerdict :=
  .ofCheck (F.checkOn B E) fun _ => F.findWitness B E (F.checkedPolys E)

/-- **The verdict is correct.** `proved`: `F (i ω)` satisfies the bounds at every `ω ≥ 0` of the
band. `violated ω`: `ω` is in the band, `den (i ω) ≠ 0`, and `ω ≥ 0` with `F (i ω)` breaking a
bound. -/
theorem verdict_holds (F : Immittance) (B : FreqBand) (E : ImmittanceBounds) :
    (F.verdict B E).HoldsWhere B (fun ω => aeval ((ω : ℂ) * I) (ofCoeffList F.den) ≠ 0)
      (fun ω => 0 ≤ ω → E.Holds (F.eval (ω * I))) := by
  unfold verdict GainVerdict.ofCheck
  split_ifs with h
  · exact fun ω hω h0 => (encloses_of_checkOn h h0 hω).2
  · rcases hw : F.findWitness B E (F.checkedPolys E) with _ | ω
    · trivial
    · have hf := List.find?_some hw
      simp only [Bool.and_eq_true, pointOk, decide_eq_true_eq, bne_iff_ne, ne_eq] at hf
      obtain ⟨⟨⟨h0, hB⟩, hQ⟩, hv⟩ := hf
      obtain ⟨hre, him, habs, hQd⟩ := F.parts_eval ω
      have hQ' : aeval ((ω : ℝ) ^ 2) (ofCoeffList F.absDen) ≠ 0 := by
        rw [← Rat.cast_pow, aeval_ratCast, sq]
        exact_mod_cast hQ
      refine ⟨FreqBand.mem_of_memRat hB, fun h0' => hQ' (by rw [hQd, h0', map_zero]), ?_⟩
      intro hH
      refine ImmittanceBounds.not_holds_of_violated hv ?_ ?_ ?_ (hH (by exact_mod_cast h0)) <;>
        simp only [hre, him, habs, sq, ← Rat.cast_mul, aeval_ratCast, Rat.cast_div]

end Immittance

end Cslib.Electrical
