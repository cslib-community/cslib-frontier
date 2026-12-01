/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Circuit.Boolean.Tableau.Decoder.Assembly
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Succinct
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.LinearReduction
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith

/-!
# The succinct tableau as a linear-size reduction

Every language `H` in `NTIME (2 ^ n)` has a `LinearReduction`
(`AlgorithmsToLowerBounds.nonempty_linearReduction`). A verifier machine for `H` runs on
`delimit x ++ w` with a certificate `w` of length `c * 2 ^ |x| + c`; its tableau formula
(`Cslib.Circuits.Boolean.Tableau.succinctCNF`, with variables numbered by bit-field labels) is
satisfiable exactly when `x ∈ H`. The decoder of that formula is the linear-size circuit of
`Tableau.Decoder.exists_decoder`, and its code is polynomial-time computable from `x`
(`MIP.computableInPolyTime_decoderCode`, with the numbers of steps and inputs `tT` and `tN` of
`O (2 ^ |x|)` in binary). The decoder reads clause numbers and writes labels least significant bit
first, which is the numbering of `Cslib.BitString.equivFin`;
`MIP.satisfiable_toCNF_iff_succinctCNF` shows that such a decoder, read through
`SuccinctVerifier.toCNF`, is satisfiable exactly when the tableau formula is.

The clause addresses have `2 log₂ T + O(1)` bits, `T = O (2 ^ |x|)`, which is linear in `|x|` but
not `|x| + O(log |x|)`: see the scope note of `AlgorithmsToLowerBounds.LinearSize`.

## Main results

* `Cslib.Complexity.AlgorithmsToLowerBounds.nonempty_linearReduction`: every language in
  `NTIME (2 ^ n)` has a `LinearReduction`.

## References

* [R. Williams, *Improving Exhaustive Search Implies Superpolynomial Lower Bounds*][Williams2010],
  author's May 4, 2010 version, proof of Theorem 6.1, printed pp. 20–21.
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Cslib _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL Filter
  Cslib.Circuits.Boolean.Tableau

/-! ### A machine for a language in `NTIME (2 ^ n)` -/

/-- A language in `NTIME (2 ^ n)` is the set of `x` with a certificate of length `c * 2 ^ |x| + c`
accepted by a deterministic machine reading `delimit x ++ w`, within
`(c' + 1) * (|delimit x| + L + 1)` steps, in the sense that after that many steps the output is
exactly `[true]`. -/
private theorem exists_machine_of_mem_NTIME {H : Set (List Bool)}
    (hH : H ∈ NTIME encBits (fun n => 2 ^ n)) :
    ∃ (k : ℕ) (State : Type) (_ : Fintype State) (_ : DecidableEq State)
      (tm : MultiTapeTM k Bool State) (c c' : ℕ), ∀ (x : List Bool) (L : ℕ),
      c * 2 ^ x.length + c ≤ L →
        (x ∈ H ↔ ∃ w : List Bool, w.length = L ∧
          OutView.ofList (tm.runFrom (tm.initCfg (delimit x ++ w))
            ((c' + 1) * ((delimit x).length + L + 1))).output = OutView.one true) := by
  obtain ⟨V, c, hV, hspec⟩ := exists_verifier_of_mem_NTIME hH
  obtain ⟨c', ⟨k, State, hfin, tm, htm⟩, -⟩ := hV
  let _ : Fintype State := Fintype.ofFinite State
  let _ : DecidableEq State := Classical.decEq State
  refine ⟨k, State, inferInstance, inferInstance, tm, c, c', fun x L hL => ?_⟩
  rw [hspec x L hL]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  have hrun := (htm (x, w)).runFrom_of_le (J := (c' + 1) * ((delimit x).length + L + 1)) (by
    beta_reduce
    rw [length_encPair, encBits_apply, encBits_apply, hw, length_delimit]
    exact Nat.mul_le_mul_right _ (Nat.le_succ c'))
  change V (x, w) = true ↔ OutView.ofList (tm.runFrom
    (tm.initCfg ((encPair encBits encBits) (x, w)))
    ((c' + 1) * ((delimit x).length + L + 1))).output = OutView.one true
  rw [hrun.2, OutView.ofList_eq_one_iff]
  simp [encBool_apply]

/-! ### The numbers of inputs and steps of the tableau -/

/-- The number of inputs of the tableau: the delimited instance and a certificate of length
`c * 2 ^ |x| + c`. -/
private def tN (c : ℕ) (x : List Bool) : ℕ := (delimit x).length + (c * 2 ^ x.length + c)

/-- The number of steps of the tableau. -/
private def tT (c c' : ℕ) (x : List Bool) : ℕ := (c' + 1) * (tN c x + 1)

private theorem tT_le (c c' : ℕ) (x : List Bool) :
    tT c c' x ≤ ((c' + 1) * (2 * c + 2)) * 2 ^ x.length := by
  unfold tT tN
  have h1 : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have h3 : c * 1 ≤ c * 2 ^ x.length := Nat.mul_le_mul_left c h2
  rw [length_delimit]
  calc (c' + 1) * (2 * x.length + 1 + (c * 2 ^ x.length + c) + 1)
      ≤ (c' + 1) * ((2 * c + 2) * 2 ^ x.length) := by
        apply Nat.mul_le_mul_left
        nlinarith
    _ = ((c' + 1) * (2 * c + 2)) * 2 ^ x.length := by ring

private theorem size_tT_le (c c' : ℕ) (x : List Bool) :
    Nat.size (tT c c' x) ≤ x.length + Nat.size ((c' + 1) * (2 * c + 2)) := by
  rw [Nat.size_le]
  have hK := Nat.lt_size_self ((c' + 1) * (2 * c + 2))
  have hP := Nat.two_pow_pos x.length
  calc tT c c' x ≤ ((c' + 1) * (2 * c + 2)) * 2 ^ x.length := tT_le c c' x
    _ < 2 ^ Nat.size ((c' + 1) * (2 * c + 2)) * 2 ^ x.length := by nlinarith
    _ = 2 ^ (x.length + Nat.size ((c' + 1) * (2 * c + 2))) := by rw [← pow_add, add_comm]

private theorem size_two_mul_tT_le (c c' : ℕ) (x : List Bool) :
    Nat.size (2 * tT c c' x) ≤ x.length + Nat.size ((c' + 1) * (2 * c + 2)) + 1 := by
  rw [Nat.size_le]
  have h := (Nat.size_le (m := tT c c' x) (n := x.length + Nat.size ((c' + 1) * (2 * c + 2)))).1
    (size_tT_le c c' x)
  calc 2 * tT c c' x < 2 * 2 ^ (x.length + Nat.size ((c' + 1) * (2 * c + 2))) := by omega
    _ = 2 ^ (x.length + Nat.size ((c' + 1) * (2 * c + 2)) + 1) := by rw [pow_succ]; ring

/-! ### Uniform construction of the decoder -/

private theorem computableInPolyTime_tN (c : ℕ) :
    ComputableInPolyTime (fun x : List Bool => tN c x) encBits encNat := by
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary := by
    fun_prop
  have hpow : ComputableInPolyTime (fun x : List Bool => 2 ^ x.length) encBits encNat :=
    binary_two_pow.comp hlen
  have hfl : ComputableInPolyTime (fun x : List Bool => 2 * x.length + 1) encBits encNat :=
    unary_to_binary.comp (by fun_prop)
  have : (fun x : List Bool => tN c x) =
      fun x => (2 * x.length + 1) + (c * 2 ^ x.length + c) := by
    funext x
    simp only [tN, length_delimit]
  rw [this]
  exact binary_add' hfl (binary_add' (binary_mul' (const c) hpow) (const c))

private theorem computableInPolyTime_tT (c c' : ℕ) :
    ComputableInPolyTime (fun x : List Bool => tT c c' x) encBits encNat := by
  have hN := computableInPolyTime_tN c
  exact binary_mul' (const (c' + 1)) (binary_add' hN (const 1))

/-- The width `a + ((s + colBits T) + timeBits T)`, with `T = tT c c' x`, is polynomial-time in
unary from the instance. -/
private theorem computableInPolyTime_widthBits (a s c c' : ℕ) :
    ComputableInPolyTime (fun x : List Bool =>
      a + ((s + Nat.size (2 * tT c c' x)) + Nat.size (tT c c' x))) encBits encUnary := by
  have hT := computableInPolyTime_tT c c'
  have h1 : ComputableInPolyTime (fun x : List Bool => Nat.size (tT c c' x)) encBits encUnary :=
    binary_size.comp hT
  have h2 : ComputableInPolyTime (fun x : List Bool => Nat.size (2 * tT c c' x)) encBits encUnary :=
    binary_size.comp (binary_mul' (const 2) hT)
  exact unary_add' (const a) (unary_add' (unary_add' (const s) h2) h1)

private theorem computableInPolyTime_clauseBits (k : ℕ) (State : Type) [Fintype State]
    (c c' : ℕ) :
    ComputableInPolyTime (fun x : List Bool => clauseBits k State (tT c c' x))
      encBits encUnary := by
  unfold clauseBits colBits timeBits
  exact computableInPolyTime_widthBits 4 (slotBits k State) c c'

private theorem computableInPolyTime_labelBits (k : ℕ) (State : Type) [Fintype State]
    (c c' : ℕ) :
    ComputableInPolyTime (fun x : List Bool => labelBits k State (tT c c' x))
      encBits encUnary := by
  unfold labelBits colBits timeBits
  exact computableInPolyTime_widthBits 2 (slotBits k State) c c'

/-- The code of the decoder of the tableau formula of the instance is polynomial-time
computable from the instance. -/
private theorem computableInPolyTime_decoderCode_tT {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (c c' : ℕ) :
    ComputableInPolyTime
      (fun x : List Bool => Tableau.Decoder.decoderCode tm (delimit x, tN c x, tT c c' x))
      encBits encCode :=
  (MIP.computableInPolyTime_decoderCode tm).comp
    (ComputableInPolyTime.delimit.prod
      ((computableInPolyTime_tN c).prod (computableInPolyTime_tT c c')))

/-! ### The reduction -/

/-- **Every language in `NTIME (2 ^ n)` has a `LinearReduction`**, from the succinct tableau
formula of a verifier and the linear-size decoder of `Tableau.Decoder.exists_decoder`. -/
theorem nonempty_linearReduction {H : Set (List Bool)}
    (hH : H ∈ NTIME encBits (fun n => 2 ^ n)) : Nonempty (LinearReduction H) := by
  obtain ⟨k, State, hF, hD, tm, c, c', hsat⟩ := exists_machine_of_mem_NTIME hH
  have := hF
  have := hD
  have hq := computableInPolyTime_clauseBits k State c c'
  have hr := computableInPolyTime_labelBits k State c c'
  have hcode := computableInPolyTime_decoderCode_tT tm c c'
  have hn : ∀ x, tN c x < 2 * tT c c' x := fun x => by
    unfold tT
    nlinarith [Nat.zero_le (tN c x), Nat.zero_le c']
  have hx : ∀ x, (delimit x).length ≤ tN c x := fun x => by unfold tN; omega
  have hdec := fun x => Tableau.Decoder.exists_decoder tm (delimit x) (hn x) (hx x)
  choose D hDcode hDsize hDspec using hdec
  have hsatx : ∀ x, (SuccinctVerifier.toCNF (D x)).Satisfiable ↔
      (succinctCNF tm (delimit x) (tN c x) (tT c c' x)).Satisfiable := fun x =>
    MIP.satisfiable_toCNF_iff_succinctCNF tm (hn x) (hx x) (D x) (hDspec x)
  -- constants
  obtain ⟨K, hK⟩ : ∃ K, K = (c' + 1) * (2 * c + 2) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = Nat.size K := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * a + slotBits k State + 8 := ⟨_, rfl⟩
  obtain ⟨lin, hlin⟩ : ∃ lin, lin = (Tableau.Decoder.sizeConst tm + 1) * E := ⟨_, rfl⟩
  have hEge : 8 ≤ E := by omega
  have hElin : E ≤ lin := by rw [hlin]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hcb : ∀ x, colBits (tT c c' x) ≤ x.length + a + 1 := fun x => by
    have := size_two_mul_tT_le c c' x
    rw [← hK, ← ha] at this
    exact this
  have htb : ∀ x, timeBits (tT c c' x) ≤ x.length + a := fun x => by
    have := size_tT_le c c' x
    rw [← hK, ← ha] at this
    exact this
  refine ⟨{
    addressBits := fun x => clauseBits k State (tT c c' x)
    variableBits := fun x => labelBits k State (tT c c' x)
    decoder := D
    lin := lin
    addressBits_polyTime := hq
    variableBits_polyTime := hr
    decoder_polyTime := ?_
    size_decoder_le := ?_
    addressBits_le := ?_
    variableBits_le := ?_
    mem_iff := ?_ }⟩
  · have : (fun x => (D x).code) =
        fun x => Tableau.Decoder.decoderCode tm (delimit x, tN c x, tT c c' x) :=
      funext hDcode
    rw [this]
    exact hcode
  · intro x
    have h1 := hDsize x
    have h2 := hcb x
    have h3 := htb x
    have h4 : (delimit x).length = 2 * x.length + 1 := length_delimit x
    change (D x).size ≤ lin * x.length + lin
    have h5 : (D x).size ≤ Tableau.Decoder.sizeConst tm *
        (colBits (tT c c' x) + timeBits (tT c c' x) + (delimit x).length + 1) := h1
    have h6 : colBits (tT c c' x) + timeBits (tT c c' x) + (delimit x).length + 1 ≤
        E * x.length + E := by nlinarith
    calc (D x).size ≤ Tableau.Decoder.sizeConst tm * (E * x.length + E) :=
          h5.trans (Nat.mul_le_mul_left _ h6)
      _ ≤ (Tableau.Decoder.sizeConst tm + 1) * (E * x.length + E) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = lin * x.length + lin := by rw [hlin]; ring
  · intro x
    have h2 := hcb x
    have h3 := htb x
    change clauseBits k State (tT c c' x) ≤ lin * x.length + lin
    unfold clauseBits
    have : E * x.length ≤ lin * x.length := Nat.mul_le_mul_right _ hElin
    nlinarith
  · intro x
    have h2 := hcb x
    have h3 := htb x
    change labelBits k State (tT c c' x) ≤ lin * x.length + lin
    unfold labelBits
    have : E * x.length ≤ lin * x.length := Nat.mul_le_mul_right _ hElin
    nlinarith
  · intro x
    rw [hsatx x, satisfiable_succinctCNF_iff tm (hn x) (hx x)]
    have hL := hsat x (c * 2 ^ x.length + c) le_rfl
    have hT : (c' + 1) * ((delimit x).length + (c * 2 ^ x.length + c) + 1) = tT c c' x := rfl
    rw [hT] at hL
    rw [hL]
    constructor
    · rintro ⟨w, hw, hout⟩
      exact ⟨delimit x ++ w, by simp [tN, hw], List.prefix_append _ _, hout⟩
    · rintro ⟨y, hy, ⟨w, rfl⟩, hout⟩
      exact ⟨w, by simpa [tN] using hy, hout⟩

end Cslib.Complexity.AlgorithmsToLowerBounds
