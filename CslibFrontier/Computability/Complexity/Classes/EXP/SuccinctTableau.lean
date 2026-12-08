/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Tableau.Decoder.Assembly
public import CslibFrontier.Computability.Circuit.Boolean.Tableau.Succinct
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Complexity.Classes.EXP.PaddedP
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# The succinct tableau of a problem in `EXP`

A problem `A ∈ EXP enc` is decided on exponentially padded instances by a problem `B ∈ P`
(`Cslib.Complexity.exists_mem_P_delimit_append_mem_iff_of_mem_EXP`). Let `tm` be a deterministic
machine deciding `B` within `C * (m + 1) ^ d` steps on words of length `m`, as in the proof that
the circuit value problem is `P`-hard (`Cslib.Complexity.CircuitValue.eval_tableau_of_computesFun`),
and put `n a = |delimit (enc a)| + 2 ^ f |enc a|`. Then `a ∈ A` exactly when the succinct tableau
formula of `tm` on the inputs of length `n a` extending `delimit (enc a)`, for
`T a = CircuitValue.timeBound C d (n a)` steps, is satisfiable
(`Cslib.Circuits.Boolean.Tableau.satisfiable_succinctCNF_iff`): the inputs beyond `delimit (enc a)`
are free, and every one of them is a padding of `a`. A satisfying assignment is the tableau of
`tm` on the canonical input `delimit (enc a) ++ 1 ^ (2 ^ f |enc a|)`. The decoder circuit of the
formula has a code computable in time polynomial in `|enc a|`, although the formula has
exponentially many clauses.

This is the tableau step in the proofs of
[Babai, Fortnow and Lund, §4.2, Proposition 4.2][BabaiFortnowLund1991] and of
[Williams, Theorem 6.1, p. 20][Williams2010], for a deterministic machine on padded instances
instead of a nondeterministic one. The nondeterministic version is
`Cslib.Complexity.MIP.exists_succinctDecoder_of_mem_NEXP`.

## Main definitions

* `Cslib.Complexity.ExpTableau`: the machine, the padding and the succinct tableau data of a
  problem in `EXP`.

## Main results

* `Cslib.Complexity.nonempty_expTableau_of_mem_EXP`: every problem in `EXP` has such data.

## References

* [L. Babai, L. Fortnow, C. Lund, *Non-deterministic exponential time has two-prover interactive
  protocols*][BabaiFortnowLund1991]
* [R. Williams, *Improving exhaustive search implies superpolynomial lower bounds*][Williams2010]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau Turing
  Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- **The succinct tableau of a problem in `EXP`**: a deterministic machine `tm`; the lengths
`n a = |delimit (enc a)| + 2 ^ f |enc a|` of the tableau inputs and the numbers
`T a = CircuitValue.timeBound C d (n a)` of its steps; and the decoder of the succinct tableau
formula of `tm` on the inputs extending `delimit (enc a)`. The formula is satisfiable exactly when
`a ∈ A` (`satisfiable_iff`), and the tableau of `tm` on `delimit (enc a) ++ 1 ^ (2 ^ f |enc a|)`
accepts when `a ∈ A` (`accepts`). -/
structure ExpTableau {α : Type} (enc : α ↪ List Bool) (A : Set α) where
  /-- The number of tapes of the machine. -/
  k : ℕ
  /-- The states of the machine. -/
  State : Type
  /-- The states are finite, as the tableau needs a code for each. -/
  [fintype : Fintype State]
  /-- Equality of states is decidable, as the tableau needs. -/
  [decidableEq : DecidableEq State]
  /-- The machine of the tableau. -/
  tm : MultiTapeTM k Bool State
  /-- The constant factor of the time bound `C * (m + 1) ^ d` on words of length `m`. -/
  C : ℕ
  /-- The exponent of the time bound `C * (m + 1) ^ d`. -/
  d : ℕ
  /-- The padding of an instance of length `m` has `2 ^ f m` bits. -/
  f : ℕ → ℕ
  /-- The number of inputs of the tableau. -/
  n : α → ℕ
  /-- The number of steps of the tableau. -/
  T : α → ℕ
  /-- The padding length `f` is computable in unary in polynomial time. -/
  f_polyTime : ComputableInPolyTime f encUnary encUnary
  /-- The tableau has the framed instance and the padding as inputs. -/
  n_eq : ∀ a, n a = (delimit (enc a)).length + 2 ^ f (enc a).length
  /-- The tableau runs for the time bound of `tm` on inputs of length `n a`. -/
  T_eq : ∀ a, T a = CircuitValue.timeBound C d (n a)
  /-- The framed instance fits in the inputs. -/
  length_delimit_le : ∀ a, (delimit (enc a)).length ≤ n a
  /-- The range of the succinct tableau: `n a < 2 * T a`. -/
  n_lt : ∀ a, n a < 2 * T a
  /-- The code of the decoder circuit is computable in time polynomial in `|enc a|`, although the
  formula has exponentially many clauses. -/
  decoderCode_polyTime : ComputableInPolyTime
    (fun a => Decoder.decoderCode tm (delimit (enc a), n a, T a)) enc encCode
  /-- The width of the clause addresses, in unary, is computable in polynomial time. -/
  clauseBits_polyTime : ComputableInPolyTime
    (fun a => Tableau.clauseBits k State (T a)) enc encUnary
  /-- The width of the variable labels, in unary, is computable in polynomial time. -/
  labelBits_polyTime : ComputableInPolyTime
    (fun a => Tableau.labelBits k State (T a)) enc encUnary
  /-- The instance `a` is in `A` exactly when the succinct tableau formula of `tm` on the inputs
  of length `n a` extending `delimit (enc a)` is satisfiable. -/
  satisfiable_iff : ∀ a, a ∈ A ↔
    (Tableau.succinctCNF tm (delimit (enc a)) (n a) (T a)).Satisfiable
  /-- The canonical input `delimit (enc a) ++ 1 ^ (2 ^ f |enc a|)` is accepted by the tableau
  when `a ∈ A`. -/
  accepts : ∀ a, a ∈ A → OutView.ofList (tm.runFrom
    (tm.initCfg (delimit (enc a) ++ List.replicate (2 ^ f (enc a).length) true)) (T a)).output =
      OutView.one true
  /-- The decoder: a circuit with the code `decoderCode`, of size linear in
  `colBits (T a) + timeBits (T a) + |delimit (enc a)|`, that reads the number of a clause and
  writes its three labelled, signed literals. -/
  decoder : ∀ a, ∃ c : Circuit signature (Tableau.clauseBits k State (T a))
      (3 * (Tableau.labelBits k State (T a) + 1)),
    c.code = Decoder.decoderCode tm (delimit (enc a), n a, T a) ∧
    c.size ≤ Decoder.sizeConst tm *
      (colBits (T a) + timeBits (T a) + (delimit (enc a)).length + 1) ∧
    ∀ idx < 2 ^ Tableau.clauseBits k State (T a),
      List.ofFn (c.eval interpretation fun i => idx.testBit i) =
        (Tableau.clauseAt tm (delimit (enc a)) (n a) (T a) idx).flatMap
          (Decoder.litBits (Tableau.labelBits k State (T a)))

attribute [instance] ExpTableau.fintype ExpTableau.decidableEq

/-- Once `tm` has run for the time bound on a word `y`, its output says whether
`padded y = true`. -/
private theorem ofList_output_eq_one_iff {k : ℕ} {State : Type} {tm : MultiTapeTM k Bool State}
    {C d : ℕ} {s : ℕ → ℕ} {padded : List Bool → Bool}
    (h : tm.ComputesFunInTimeAndSpace encBits encBool padded (fun z => C * (z.length + 1) ^ d)
      fun z => s z.length) {y : List Bool} {J : ℕ} (hJ : C * (y.length + 1) ^ d ≤ J) :
    OutView.ofList (tm.runFrom (tm.initCfg y) J).output = OutView.one true ↔
      padded y = true := by
  have hrun := ((h y).runFrom_of_le (by simpa only [encBits_apply] using hJ)).2
  simp only [encBits_apply, encBool_apply] at hrun
  rw [hrun, OutView.ofList_eq_one_iff]
  simp

/-- **Every problem in `EXP` has a succinct tableau**: pad it into `P`
(`Cslib.Complexity.exists_mem_P_delimit_append_mem_iff_of_mem_EXP`), decide the padded problem by a
machine, and decode the succinct tableau formula of that machine on the padded inputs
(`Cslib.Circuits.Boolean.Tableau.Decoder.exists_decoder`) with its code from
`Cslib.Complexity.MIP.computableInPolyTime_decoderCode`. -/
theorem nonempty_expTableau_of_mem_EXP {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ EXP enc) : Nonempty (ExpTableau enc A) := by
  obtain ⟨B, ⟨g, hg, hBg⟩, f, hf, hpad⟩ := exists_mem_P_delimit_append_mem_iff_of_mem_EXP hA
  obtain ⟨t, s, ht, -, k, State, hfin, tm, htm⟩ := hg
  obtain ⟨C, d, htC⟩ := polynomiallyBounded_iff_le.mp ht
  let _ : Fintype State := Fintype.ofFinite State
  let _ : DecidableEq State := Classical.decEq State
  let n : α → ℕ := fun a => (delimit (enc a)).length + 2 ^ f (enc a).length
  let T : α → ℕ := fun a => CircuitValue.timeBound C d (n a)
  have hcomp : tm.ComputesFunInTimeAndSpace encBits encBool g (fun z => C * (z.length + 1) ^ d)
      fun z => s z.length :=
    htm.mono (fun z => by simpa only [encBits_apply] using htC z.length)
      fun z => by simp only [encBits_apply, le_refl]
  have hn_len (a : α) : (delimit (enc a)).length ≤ n a := Nat.le_add_right _ _
  have hn_T (a : α) : n a < 2 * T a := by
    simp only [T, CircuitValue.timeBound]
    omega
  have hpad' (a : α) (u : List Bool) (hu : 2 ^ f (enc a).length ≤ u.length) :
      g (delimit (enc a) ++ u) = true ↔ a ∈ A :=
    (hBg _).symm.trans (hpad a u hu)
  -- the runs on the free extensions of `delimit (enc a)`
  have hout (a : α) {y : List Bool} (hy : y.length = n a) :
      OutView.ofList (tm.runFrom (tm.initCfg y) (T a)).output = OutView.one true ↔
        g y = true :=
    ofList_output_eq_one_iff hcomp (by simp only [T, CircuitValue.timeBound, hy]; omega)
  have hacc (a : α) (ha : a ∈ A) : OutView.ofList (tm.runFrom
      (tm.initCfg (delimit (enc a) ++ List.replicate (2 ^ f (enc a).length) true)) (T a)).output =
        OutView.one true :=
    (hout a (by simp [n])).2 ((hpad' a _ (by simp)).2 ha)
  have hsat (a : α) :
      a ∈ A ↔ (Tableau.succinctCNF tm (delimit (enc a)) (n a) (T a)).Satisfiable := by
    rw [Tableau.satisfiable_succinctCNF_iff tm (hn_T a) (hn_len a)]
    constructor
    · exact fun ha => ⟨_, by simp [n], List.prefix_append _ _, hacc a ha⟩
    · rintro ⟨y, hy, ⟨u, rfl⟩, hy'⟩
      refine (hpad' a u ?_).1 ((hout a hy).1 hy')
      simp only [n, List.length_append, length_delimit] at hy
      omega
  -- the polynomial-time computation of the data
  have hlen : ComputableInPolyTime (fun a => (enc a).length) enc encUnary := encoding_length enc
  have hdel : ComputableInPolyTime (fun a => (delimit (enc a)).length) enc encNat := by
    simp only [length_delimit]
    exact unary_to_binary.comp (by fun_prop)
  have hn_pt : ComputableInPolyTime n enc encNat :=
    binary_add' hdel (binary_two_pow.comp (hf.comp hlen))
  have hT_pt : ComputableInPolyTime T enc encNat :=
    binary_add' (binary_add' (binary_mul' (const C) (binary_pow' (binary_add' hn_pt (const 1))
      (const d))) hn_pt) (const 1)
  have hcol : ComputableInPolyTime (fun a => colBits (T a)) enc encUnary :=
    binary_size.comp (binary_mul' (const 2) hT_pt)
  have htime : ComputableInPolyTime (fun a => timeBits (T a)) enc encUnary :=
    binary_size.comp hT_pt
  have hp := unary_add' (unary_add' (const (slotBits k State)) hcol) htime
  refine ⟨⟨k, State, tm, C, d, f, n, T, hf, fun _ => rfl, fun _ => rfl, hn_len, hn_T,
    ?_, ?_, ?_, hsat, hacc, fun a => ?_⟩⟩
  · exact (MIP.computableInPolyTime_decoderCode tm).comp
      ((by fun_prop : ComputableInPolyTime (fun a => delimit (enc a)) enc encBits).prod
        (hn_pt.prod hT_pt))
  · unfold Tableau.clauseBits
    exact unary_add' (const 4) hp
  · unfold Tableau.labelBits
    exact unary_add' (const 2) hp
  · exact Decoder.exists_decoder tm (delimit (enc a)) (hn_T a) (hn_len a)

end Cslib.Complexity
