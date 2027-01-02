/-
Copyright (c) 2026 Anthropic, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.Parity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Threshold.CommonSubcube
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# How many threshold gates parity needs

**Theorem 1.1** of the note on threshold circuits for parity
[AnthropicCryptoNotes2026ParityThreshold]: let `n ≥ 3` and `d ≥ 2`. A threshold circuit of depth
exactly `d`, with arbitrary real weights, that computes the parity of `n` bits has more than
`(d - 1) / 10⁵ · (n / ⌈log n⌉²) ^ (1 / (d - 1))` gates
(`WeightedThreshold.lt_size_of_computes_parity`). Counting the ones digit by digit gives circuits of
depth `d` with `O(n ^ (1 / (d - 1)))` gates, so this is optimal up to a factor
`O((log n) ^ (2 / (d - 1)))`, improving the exponent `1 / (2 (d - 1))` of Impagliazzo, Paturi and
Saks [ImpagliazzoPaturiSaks1997].

The proof follows [ImpagliazzoPaturiSaks1997] with Theorem 1.2
(`CommonSubcube.exists_refines_constOn_of_isLTF`) in place of their bound on subcubes. Let level
`j` have `m_j` gates. Working up from level one, the gates below level `j` are constant on a
subcube; there the gates of level `j` compute threshold functions of the free bits, and by
Theorem 1.2 they are constant on a subcube of it whose dimension is smaller by the factor
`max 1 (10⁵ m_j)`. Once every gate below the top level is constant, the output computes a
threshold function of the free bits, which cannot be their parity on two or more bits: no line
separates the two diagonals of a square. Hence `n < ∏_{j < d} max 1 (10⁵ m_j) · ⌈log n⌉²`
and the inequality of arithmetic and
geometric means bounds `∑_j m_j`.

The circuits are those of the library over `WeightedThreshold.signature`: every gate is a real
weighted threshold gate of any fan-in, the size `Circuit.size` counts all gates, the output gate
included, and inputs are free. The depth `Circuit.depth` is the largest number of gates on a path
to the output, where a path may also start at a gate without arguments; the paper counts only paths
from input bits. All that the proof uses of the exact depth is that the circuit has depth at most
`d` and at least `d` gates, which both notions imply (`WeightedThreshold.lt_size_of_computes_parity`
takes the library's depth, `WeightedThreshold.lt_size_of_computes_parity_of_depth_le` the bound
on the depth and the size).

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.lt_size_of_computes_parity_of_depth_le`: Theorem 1.1
  for circuits of depth at most `d` with at least `d` gates.
* `Cslib.Circuits.Boolean.WeightedThreshold.lt_size_of_computes_parity`: Theorem 1.1.

## References

* [Anthropic, *How Many Threshold Gates Parity Needs*, Theorem 1.1 and Section 4]
  [AnthropicCryptoNotes2026ParityThreshold]
* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*]
  [ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Real
open Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

variable {n : ℕ}

/-! ### Threshold functions and parity -/

/-- A threshold gate reading fixed gate values computes a threshold function of the inputs. -/
private theorem isLTF_gateValue {N : ℕ} (w : Fin n → ℝ) (v : Fin N → ℝ) (b : ℝ)
    (y : Fin N → Bool) : IsLTF fun x => gateValue w v b x y := by
  refine ⟨w, b - ∑ j, if y j then v j else 0, fun x => ?_⟩
  have hsum : (∑ i, if x i then w i else 0) = ∑ i, w i * (x i).toNat :=
    sum_congr rfl fun i _ => by cases x i <;> simp
  simp only [gateValue, ltfEval, hsum, sub_le_iff_le_add]

/-- The value of a weighted sum after setting one bit. -/
private theorem sum_mul_update (a : Fin n → ℝ) (x : BitString n) (i : Fin n) (c : Bool) :
    ∑ k, a k * (Function.update x i c k).toNat =
      ∑ k, a k * (x k).toNat + a i * ((c.toNat : ℝ) - (x i).toNat) := by
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, Fintype.sum_eq_single i fun k hk => by
    rw [Function.update_of_ne hk, sub_self], Function.update_self, mul_sub]

/-- No threshold function computes parity on a subcube of dimension two or more: no line separates
the two diagonals of a square. -/
private theorem not_forall_ltf_eq_parity {f : BitString n → Bool} (hf : IsLTF f)
    (z : BitString n) {F : Finset (Fin n)} (two : 2 ≤ #F) :
    ¬∀ x, AgreesOff F z x → f x = parity n x := by
  intro agree
  obtain ⟨a, θ, hf⟩ := hf
  obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.1 two
  let s (x : BitString n) : ℝ := ∑ k, a k * (x k).toNat
  have side (x) (hx : AgreesOff F z x) : θ ≤ s x ↔ parity n x = true := by
    rw [← agree x hx, hf, ltfEval, decide_eq_true_iff]
  have flip_mem {x} (k) (hk : k ∈ F) (hx : AgreesOff F z x) :
      AgreesOff F z (Function.update x k (!x k)) := fun l hl => by
    rw [Function.update_of_ne (fun e : l = k => hl (e ▸ hk)), hx l hl]
  let zi := Function.update z i (!z i)
  let zj := Function.update z j (!z j)
  let zij := Function.update zj i (!zj i)
  have h00 := side z (AgreesOff.refl F z)
  have h10 := side zi (flip_mem i hi (AgreesOff.refl F z))
  have h01 := side zj (flip_mem j hj (AgreesOff.refl F z))
  have h11 := side zij (flip_mem i hi (flip_mem j hj (AgreesOff.refl F z)))
  have hzj : zj i = z i := Function.update_of_ne ne _ z
  have parallel : s zij + s z = s zi + s zj := by
    simp only [s, zij, zi, sum_mul_update, hzj]
    ring
  have p10 : parity n zi = !parity n z := parity_update_not z i
  have p01 : parity n zj = !parity n z := parity_update_not z j
  have p11 : parity n zij = parity n z := by
    simp only [zij, parity_update_not, p01, Bool.not_not]
  cases h : parity n z
  · simp only [h, p10, p01, p11, Bool.not_false, iff_true, Bool.false_eq_true, iff_false,
      not_le] at h00 h10 h01 h11
    linarith
  · simp only [h, p10, p01, p11, Bool.not_true, iff_true, Bool.false_eq_true, iff_false,
      not_le] at h00 h10 h01 h11
    linarith

/-! ### Removing one level at a time -/

/-- The number of gates in level `ℓ`. -/
private noncomputable def levelWidth (C : LeveledCircuit n ℝ) (ℓ : ℕ) : ℕ := #{g | C.level g = ℓ}

/-- All gates below level `ℓ` are constant on the subcube `(z, F)`. -/
private def ConstantBelow (C : LeveledCircuit n ℝ) (ℓ : ℕ) (z : BitString n)
    (F : Finset (Fin n)) : Prop :=
  ∀ g, C.level g < ℓ → ConstOn (fun x => C.eval x g) z F

variable {C : LeveledCircuit n ℝ}

/-- Where the lower levels are constant, a gate computes a threshold function. -/
private theorem constantBelow_exists_isLTF {ℓ : ℕ} {z : BitString n} {F : Finset (Fin n)}
    (h : ConstantBelow C ℓ z F) {g : Fin C.N} (hg : C.level g ≤ ℓ) :
    ∃ f, IsLTF f ∧ ∀ x, AgreesOff F z x → C.eval x g = f x := by
  refine ⟨_, isLTF_gateValue (C.w g) (C.v g) (C.b g) (C.eval z), fun x hx => ?_⟩
  rw [C.eval_gate]
  unfold gateValue
  congr 3
  refine sum_congr rfl fun j _ => ?_
  by_cases hv : C.v g j = 0
  · simp [hv]
  · have hlt : C.level j < C.level g := not_not.1 fun hn => hv (C.v_eq_zero g j hn)
    rw [show C.eval x j = C.eval z j from h j (hlt.trans_le hg) x z hx (AgreesOff.refl F z)]

/-- **One stage**: the next level becomes constant too, on a subcube whose dimension is smaller by
the factor `max 1 (10⁵ m)`, where `m` is the width of the level. -/
private theorem constantBelow_succ {ℓ k : ℕ} {z : BitString n} {F : Finset (Fin n)}
    (h : ConstantBelow C ℓ z F) (pos : 0 < k) (large : logb 2 n ^ 2 ≤ k)
    (card : #F = max 1 (10 ^ 5 * levelWidth C ℓ) * k) :
    ∃ z' F', #F' = k ∧ ConstantBelow C (ℓ + 1) z' F' := by
  classical
  rcases Nat.eq_zero_or_pos (levelWidth C ℓ) with empty | nonempty
  · refine ⟨z, F, by simpa [empty] using card, fun g hg => h g ?_⟩
    have : C.level g ≠ ℓ := fun e => by
      have := (filter_eq_empty_iff.1 (card_eq_zero.1 empty)) (mem_univ g)
      exact this e
    omega
  rw [max_eq_right (by omega)] at card
  let e := Fintype.equivFinOfCardEq (α := {g // C.level g = ℓ})
    ((Fintype.card_subtype _).trans rfl)
  have narrow : 32 * levelWidth C ℓ ≤ n := by
    have := card_finset_fin_le F
    have := Nat.le_mul_of_pos_right (10 ^ 5 * levelWidth C ℓ) pos
    omega
  have k_large : logb 2 (32 * (levelWidth C ℓ : ℝ)) ^ 2 ≤ k := by
    refine le_trans ?_ large
    have h32 : (1 : ℝ) ≤ 32 * levelWidth C ℓ := by
      have : (1 : ℝ) ≤ levelWidth C ℓ := Nat.one_le_cast.2 nonempty
      linarith
    exact pow_le_pow_left₀ (logb_nonneg one_lt_two h32)
      (logb_le_logb_of_le one_lt_two (by linarith) (by exact_mod_cast narrow)) 2
  choose f hf agree using fun g : {g // C.level g = ℓ} => constantBelow_exists_isLTF h g.property.le
  obtain ⟨z', F', hR, hF', const⟩ := CommonSubcube.exists_refines_constOn_of_isLTF nonempty
    k_large z F (by rw [card]) (fun i => f (e.symm i)) fun i => hf _
  refine ⟨z', F', hF', fun g hg x y hx hy => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hg with lower | same
  · exact h g lower x y (hR.agreesOff hx) (hR.agreesOff hy)
  · have hg' := e.symm_apply_apply ⟨g, same⟩
    change C.eval x g = C.eval y g
    rw [agree ⟨g, same⟩ x (hR.agreesOff hx), agree ⟨g, same⟩ y (hR.agreesOff hy), ← hg']
    exact const (e ⟨g, same⟩) x y hx hy

/-- **All the stages** up to level `j + 1`. -/
private theorem exists_constantBelow (C : LeveledCircuit n ℝ) (j : ℕ) {k : ℕ} (pos : 0 < k)
    (large : logb 2 n ^ 2 ≤ k)
    (room : (∏ i ∈ range j, max 1 (10 ^ 5 * levelWidth C (i + 1))) * k ≤ n) :
    ∃ z F, #F = k ∧ ConstantBelow C (j + 1) z F := by
  induction j generalizing k with
  | zero =>
    obtain ⟨F, -, card⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k)
      (by simpa using room)
    exact ⟨fun _ => false, F, card, fun g hg => absurd (C.one_le_level g) (by omega)⟩
  | succ j ih =>
    have le : k ≤ max 1 (10 ^ 5 * levelWidth C (j + 1)) * k := Nat.le_mul_of_pos_left k (by omega)
    obtain ⟨z, F, card, h⟩ := ih (pos.trans_le le) (large.trans (Nat.cast_le.2 le))
      (by rwa [← mul_assoc, ← prod_range_succ])
    exact constantBelow_succ h pos large card

/-- A circuit whose output is a gate of level at most `e + 1` of a leveled threshold circuit that
computes parity: the widths of the levels below `e + 1` have a large product. -/
private theorem lt_prod_mul_of_leveled (hn : 3 ≤ n) (C : LeveledCircuit n ℝ) (e : ℕ) (o : Fin C.N)
    (ho : C.level o ≤ e + 1) (computes : ∀ x, C.eval x o = parity n x) :
    n < (∏ j ∈ range e, max 1 (10 ^ 5 * levelWidth C (j + 1))) * ⌈logb 2 n⌉₊ ^ 2 := by
  have two : 1 < ⌈logb 2 n⌉₊ := Nat.lt_ceil.2 <| by
    rw [Nat.cast_one, lt_logb_iff_rpow_lt one_lt_two (Nat.cast_pos.2 (by omega)), rpow_one]
    exact_mod_cast (by omega : 2 < n)
  have four : 4 ≤ ⌈logb 2 n⌉₊ ^ 2 := Nat.pow_le_pow_left two 2
  by_contra! room
  obtain ⟨z, F, card, h⟩ := exists_constantBelow C e (k := ⌈logb 2 n⌉₊ ^ 2) (by omega)
    (by
      push_cast
      exact pow_le_pow_left₀ (logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n)))
        (Nat.le_ceil _) 2) room
  obtain ⟨f, hf, agree⟩ := constantBelow_exists_isLTF h ho
  exact not_forall_ltf_eq_parity hf z (F := F) (by omega) fun x hx =>
    (agree x hx).symm.trans (computes x)

/-- The levels `1, …, e` hold at most all the gates. -/
private theorem sum_width_le (C : LeveledCircuit n ℝ) (e : ℕ) :
    ∑ j ∈ range e, levelWidth C (j + 1) ≤ C.N := by
  have h (j : ℕ) : levelWidth C (j + 1) = #{g | C.level g - 1 = j} := by
    unfold levelWidth
    congr 1
    ext g
    have := C.one_le_level g
    simp only [mem_filter, mem_univ, true_and]
    omega
  simp only [h]
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le _ _).trans (card_univ.trans (Fintype.card_fin _)).le

/-- The inequality of arithmetic and geometric means. If the mean is at least `3`, there is room to
round the small factors up to `1`, since `T exp (y / T - 1)` is at least both `y` and `1`. -/
private theorem prod_max_one_le {e : ℕ} {y : ℕ → ℝ} {T : ℝ} (nonneg : ∀ j, 0 ≤ y j)
    (large : 3 ≤ T) (mean : ∑ j ∈ range e, y j ≤ e * T) :
    ∏ j ∈ range e, max 1 (y j) ≤ T ^ e := by
  have pos : 0 < T := by linarith
  have tangent (j) : max 1 (y j) ≤ T * exp (y j / T - 1) := by
    refine max_le ?_ ((div_le_iff₀' pos).1 (by linarith [add_one_le_exp (y j / T - 1)]))
    calc 1 ≤ 3 * exp (-1) := by linarith [exp_neg_one_gt_d9]
      _ ≤ _ := mul_le_mul large (exp_le_exp.2 (by linarith [div_nonneg (nonneg j) pos.le]))
          (exp_pos _).le pos.le
  calc _ ≤ ∏ j ∈ range e, T * exp (y j / T - 1) :=
        prod_le_prod₀ (fun _ _ => le_max_of_le_left zero_le_one) fun j _ => tangent j
    _ = T ^ e * exp ((∑ j ∈ range e, y j) / T - e) := by
        simp [prod_mul_distrib, ← exp_sum, sum_div]
    _ ≤ T ^ e := mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.2 (sub_nonpos.2 ((div_le_iff₀ pos).2 mean)))

/-- **Theorem 1.1 for depth at most `d`**: let `n ≥ 3` and `d ≥ 2`. A weighted threshold circuit
of depth at most `d` with at least `d` gates that computes the parity of `n` bits has more than
`(d - 1) / 10⁵ · (n / ⌈log n⌉²) ^ (1 / (d - 1))` gates
[AnthropicCryptoNotes2026ParityThreshold]. -/
theorem lt_size_of_computes_parity_of_depth_le {d : ℕ} (c : Circuit signature n 1)
    (hc : c.Computes interpretation (single (parity n))) (hn : 3 ≤ n) (hd : 2 ≤ d)
    (hdepth : c.depth ≤ d) (hs : d ≤ c.size) :
    ((d : ℝ) - 1) / 10 ^ 5 * ((n : ℝ) / ⌈logb 2 n⌉₊ ^ 2) ^ (1 / ((d : ℝ) - 1)) < c.size := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  cases ho : c.outputs 0 with
  | input i => exact absurd (le_one_of_computes_parity_of_input c hc ho) (by omega)
  | gate o =>
  obtain ⟨hlev, hval⟩ := leveled_of_computes_parity c hc hdepth ho
  set C := toLeveled c.program (e + 1)
  have product := lt_prod_mul_of_leveled hn C e o (hlev o) hval
  have e_pos : (0 : ℝ) < e := Nat.cast_pos.2 (by omega)
  have e_le : (e : ℝ) ≤ c.size := Nat.cast_le.2 (by omega)
  have log_pos : (0 : ℝ) < ⌈logb 2 n⌉₊ :=
    Nat.cast_pos.2 (Nat.ceil_pos.2 (logb_pos one_lt_two (Nat.one_lt_cast.2 (by omega))))
  have gates : ∑ j ∈ range e, (levelWidth C (j + 1) : ℝ) ≤ c.size := by
    exact_mod_cast sum_width_le C e
  have power : ((n : ℝ) / ⌈logb 2 n⌉₊ ^ 2) < (10 ^ 5 * c.size / e : ℝ) ^ e := calc
    _ < ∏ j ∈ range e, max 1 (10 ^ 5 * levelWidth C (j + 1) : ℝ) :=
        (div_lt_iff₀ (pow_pos log_pos 2)).2 (by exact_mod_cast product)
    _ ≤ (10 ^ 5 * c.size / e : ℝ) ^ e :=
        prod_max_one_le (fun j => by positivity) ((le_div_iff₀ e_pos).2 (by nlinarith))
          (by rw [← mul_sum, mul_div_cancel₀ _ e_pos.ne']; linarith)
  have root := rpow_lt_rpow (by positivity) power (inv_pos.2 e_pos)
  rw [pow_rpow_inv_natCast (by positivity) (by omega), lt_div_iff₀ e_pos] at root
  rw [Nat.cast_succ, add_sub_cancel_right, one_div]
  nlinarith

/-- A gate has depth at most its index plus one. -/
private theorem depths_le_add_one {σ : Signature} {g : ℕ} (p : Program σ n g) (k : Fin g) :
    p.depths k ≤ k + 1 := by
  obtain ⟨k, hk⟩ := k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rw [p.depths_eq_depth_lines, Line.depth_le_add_one_iff]
  intro a
  cases hw : (p.lines ⟨k, hk⟩).wires a with
  | input i => simp
  | gate j =>
    have hj : j < (⟨k, hk⟩ : Fin g) := p.lt_of_lines_wires_eq_gate _ a j hw
    rw [Program.wireDepths_gateWire]
    have hj' : j.val < k := hj
    have := ih j.val hj' j.isLt
    rw [Fin.eta] at this
    change p.depths j ≤ k
    omega

/-- A circuit is no deeper than its number of gates. -/
private theorem depth_le_size {σ : Signature} {m : ℕ} (c : Circuit σ n m) : c.depth ≤ c.size := by
  rw [← c.depthWith_one, c.depthWith_le_iff]
  intro j
  rw [Program.wireDepthsWith_one]
  cases c.outputs j with
  | input i => simp
  | gate k => rw [Program.wireDepths_gateWire]; exact (depths_le_add_one _ k).trans k.isLt

/-- **Theorem 1.1 (how many threshold gates parity needs)**: let `n ≥ 3` and `d ≥ 2`. A weighted
threshold circuit, with arbitrary real weights, of depth exactly `d` that computes the parity of
`n` bits has more than `(d - 1) / 10⁵ · (n / ⌈log n⌉²) ^ (1 / (d - 1))` gates
[AnthropicCryptoNotes2026ParityThreshold]. -/
theorem lt_size_of_computes_parity {d : ℕ} (c : Circuit signature n 1)
    (hc : c.Computes interpretation (single (parity n))) (hn : 3 ≤ n) (hd : 2 ≤ d)
    (hdepth : c.depth = d) :
    ((d : ℝ) - 1) / 10 ^ 5 * ((n : ℝ) / ⌈logb 2 n⌉₊ ^ 2) ^ (1 / ((d : ℝ) - 1)) < c.size :=
  lt_size_of_computes_parity_of_depth_le c hc hn hd hdepth.le (hdepth ▸ depth_le_size c)

/-! ### Examples -/

/-- Theorem 1.1 at concrete parameters: a weighted threshold circuit of depth two computing the
parity of `2 ^ 40` bits has more than `6871` gates, since `⌈log 2 ^ 40⌉ = 40`. -/
private example (c : Circuit signature (2 ^ 40) 1)
    (hc : c.Computes interpretation (single (parity (2 ^ 40)))) (hdepth : c.depth = 2) :
    6871 < c.size := by
  have h := lt_size_of_computes_parity c hc (by norm_num) le_rfl hdepth
  have hlog : ⌈logb 2 ((2 ^ 40 : ℕ) : ℝ)⌉₊ = 40 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, logb_pow, logb_self_eq_one one_lt_two, mul_one]
    exact_mod_cast Nat.ceil_natCast 40
  rw [hlog] at h
  norm_num at h
  exact_mod_cast (by linarith : (6871 : ℝ) < c.size)

end Cslib.Circuits.Boolean.WeightedThreshold
