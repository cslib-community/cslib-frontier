/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.SingleCycle
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.SparseCompleteness
import CslibFrontier.Computability.Circuit.Simulation

/-!
# The Boolean verifier of Section 11

A *weighted Boolean verifier* [OpenAI, Section 3.3][OpenAI2026HamiltonianPermanent] is a Boolean
circuit of fan-in two (`Cslib.Circuits.fullSignature 2 Bool`) that takes guesses, tests acceptance
and computes a list of bits, each weighted by a constant or by a variable, every variable occurring
once in the list. Its value is the sum, over the accepted guesses, of the product of the weights of
the listed bits that are true (`Cslib.Circuits.IncidenceCNF.WeightedVerifier.value`). Its length
counts the guesses, the gates, the wires and the listed bits
(`Cslib.Circuits.IncidenceCNF.WeightedVerifier.length`). Lemma 3.4 of that paper projects the
Hamiltonian cycle polynomial of order `O(s + 1)` onto the value of every verifier of length `s`,
with each variable on a single arc (`Cslib.Circuits.IncidenceCNF.SparseCompletenessProjection`;
the lemma also bounds the degrees of the graph and makes the variable arcs disjoint, which is not
needed here). It holds over every field
(`Cslib.Circuits.IncidenceCNF.sparseCompletenessProjection`), by
`Cslib.Circuits.Circuit.exists_hamiltonianCycleSum_labels` with order at most `148 (s + 1)`.

Section 11 of [Anonymous][Anonymous2026MonotoneCNF] expands `P_n` over pairs of disjoint vertex
sets `I, J`:
`P_n = ∑_{I ∩ J = ∅} (-1)^{|J|} x^{I ∪ J} ∏_{e ⊄ I} y_e`.
Its verifier guesses `I` and `J`, accepts when they are disjoint, and lists a bit `v ∈ I ∪ J`
weighted `x_v` for each vertex, a bit `e ⊄ I` weighted `y_e` for each edge and the parity of `|J|`
weighted `-1` (`Cslib.Circuits.IncidenceCNF.incidenceVerifier`). Its value is `P_n` over every
commutative ring (`Cslib.Circuits.IncidenceCNF.value_incidenceVerifier`), and its length is at most
`15 N + 3` on `N = n + n (n - 1) / 2` bits
(`Cslib.Circuits.IncidenceCNF.length_incidenceVerifier_le`). So Lemma 3.4 gives the projection
that Corollary 6 needs (`Cslib.Circuits.IncidenceCNF.verifierProjection`), and the Section 11
transfer to the single-cycle predicate rests on the bound of Theorem 1 alone
(`Cslib.Circuits.IncidenceCNF.rpow_le_size_cycleFn_of_smlBound`).

## Main definitions

* `Cslib.Circuits.IncidenceCNF.WeightedVerifier`: weighted Boolean verifiers, their value and
  length.
* `Cslib.Circuits.IncidenceCNF.SparseCompletenessProjection`: the statement of Lemma 3.4.
* `Cslib.Circuits.IncidenceCNF.incidenceVerifier`: the verifier of Section 11 for `P_n`.

## Main results

* `Cslib.Circuits.IncidenceCNF.value_incidenceVerifier`: its value is `P_n`.
* `Cslib.Circuits.IncidenceCNF.length_incidenceVerifier_le`: its length is `O(N)`.
* `Cslib.Circuits.IncidenceCNF.sparseCompletenessProjection`: Lemma 3.4, over every field.
* `Cslib.Circuits.IncidenceCNF.verifierProjection`: the projection of Section 11.
* `Cslib.Circuits.IncidenceCNF.rpow_le_size_cycleFn_of_smlBound`: the Section 11 transfer,
  conditional on `SMLBound` only.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Corollary 6 and Section 11][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 3.3 and
  Lemma 3.4][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open MvPolynomial BitString Finset Filter

/-! ### Weighted Boolean verifiers -/

/-- A *weighted Boolean verifier* with variables `Fin N` [OpenAI, Section 3.3]
[OpenAI2026HamiltonianPermanent]: a Boolean circuit of fan-in two on `guesses` bits whose output
`0` tests acceptance and whose other outputs are the `listed` bits, each weighted by a variable
(`.inl`) or a constant (`.inr`), every variable occurring at most once. -/
structure WeightedVerifier (F : Type*) (N : ℕ) where
  /-- The number of guessed bits. -/
  guesses : ℕ
  /-- The number of listed bits. -/
  listed : ℕ
  /-- The circuit: output `0` accepts, output `j.succ` is listed bit `j`. -/
  circuit : Circuit (fullSignature 2 Bool) guesses (listed + 1)
  /-- The weight of each listed bit: a variable or a constant. -/
  weight : Fin listed → Fin N ⊕ F
  /-- Each variable weights at most one listed bit. -/
  injective : ∀ a b v, weight a = .inl v → weight b = .inl v → a = b

namespace WeightedVerifier

variable {F : Type*} {N : ℕ}

/-- Whether the verifier accepts the guesses `g`. -/
abbrev accepts (V : WeightedVerifier F N) (g : Fin V.guesses → Bool) : Bool :=
  V.circuit.eval fullInterpretation g 0

/-- Listed bit `j` on the guesses `g`. -/
abbrev bit (V : WeightedVerifier F N) (g : Fin V.guesses → Bool) (j : Fin V.listed) : Bool :=
  V.circuit.eval fullInterpretation g j.succ

/-- The *value* of a verifier: the sum, over the accepted guesses, of the product of the weights of
the listed bits that are true. -/
@[expose] noncomputable def value [CommRing F] (V : WeightedVerifier F N) :
    MvPolynomial (Fin N) F :=
  ∑ g, if V.accepts g then ∏ j, (if V.bit g j then Sum.elim X C (V.weight j) else 1) else 0

/-- The weight of a gate in the length: one for the gate and one for each wire into it. -/
abbrev gateWeight (op : (fullSignature 2 Bool).Op) : ℕ := (fullSignature 2 Bool).Arity op + 1

/-- The *length* of a verifier: its guesses, gates, wires into gates and listed bits. -/
@[expose] def length (V : WeightedVerifier F N) : ℕ :=
  V.guesses + V.circuit.program.cost gateWeight + V.listed

end WeightedVerifier

/-- **Sparse completeness projections**, the statement of [OpenAI, Lemma 3.4]
[OpenAI2026HamiltonianPermanent] for the Hamiltonian cycle polynomial: for an absolute `A`, the
value of every weighted Boolean verifier of length `s` over the field `F` is the Hamiltonian cycle
sum of a labelling of order at most `A (s + 1)` with each variable on at most one arc. The lemma
also bounds the in- and out-degrees by three and makes the variable arcs disjoint; that part is not
stated. It is proved in `Cslib.Circuits.IncidenceCNF.sparseCompletenessProjection`. -/
def SparseCompletenessProjection (F : Type*) [Field F] : Prop :=
  ∃ A : ℕ, ∀ (N : ℕ) (V : WeightedVerifier F N), ∃ m ≤ A * (V.length + 1),
    ∃ ℓ : ArcLabels F N m, ℓ.matrix.hamiltonianCycleSum = V.value

/-! ### Boolean formulas of fan-in two -/

section Formulas

variable {k : ℕ}

/-- The binary operation `f` as a gate of fan-in two. -/
private def gate2 (f : Bool → Bool → Bool) (a b : Formula (fullSignature 2 Bool) k) :
    Formula (fullSignature 2 Bool) k :=
  .gate (.fn fun x => f (x 0) (x 1)) ![a, b]

/-- The constant `c`. -/
private def constB (c : Bool) : Formula (fullSignature 2 Bool) k :=
  .gate (.con c) fun i => Fin.elim0 i

/-- The conjunction of `m` formulas. -/
private def andF : (m : ℕ) → (Fin m → Formula (fullSignature 2 Bool) k) →
    Formula (fullSignature 2 Bool) k
  | 0, _ => constB true
  | m + 1, f => gate2 (· && ·) (f 0) (andF m (Fin.tail f))

/-- The parity of `m` formulas. -/
private def xorF : (m : ℕ) → (Fin m → Formula (fullSignature 2 Bool) k) →
    Formula (fullSignature 2 Bool) k
  | 0, _ => constB false
  | m + 1, f => gate2 xor (f 0) (xorF m (Fin.tail f))

private theorem eval_gate2 (f : Bool → Bool → Bool) (a b : Formula (fullSignature 2 Bool) k)
    (x : Fin k → Bool) :
    (gate2 f a b).eval fullInterpretation x =
      f (a.eval fullInterpretation x) (b.eval fullInterpretation x) :=
  rfl

private theorem eval_constB (c : Bool) (x : Fin k → Bool) :
    (constB c : Formula (fullSignature 2 Bool) k).eval fullInterpretation x = c :=
  rfl

private theorem eval_andF (x : Fin k → Bool) :
    ∀ (m : ℕ) (f : Fin m → Formula (fullSignature 2 Bool) k),
      (andF m f).eval fullInterpretation x = true ↔ ∀ i, (f i).eval fullInterpretation x = true
  | 0, f => by simp [andF, eval_constB]
  | m + 1, f => by
    rw [andF, eval_gate2, Bool.and_eq_true, eval_andF x m (Fin.tail f), Fin.forall_fin_succ]
    rfl

/-- The sign of the parity of `m` formulas is the product of their signs. -/
private theorem sign_xorF {R : Type*} [CommRing R] (x : Fin k → Bool) :
    ∀ (m : ℕ) (f : Fin m → Formula (fullSignature 2 Bool) k),
      (if (xorF m f).eval fullInterpretation x then (-1 : R) else 1) =
        ∏ i, if (f i).eval fullInterpretation x then -1 else 1
  | 0, f => by simp [xorF, eval_constB]
  | m + 1, f => by
    have ih := sign_xorF (R := R) x m (Fin.tail f)
    simp only [Fin.tail] at ih
    rw [xorF, eval_gate2, Fin.prod_univ_succ]
    refine Eq.trans ?_ (congrArg
      (fun t => (if (f 0).eval fullInterpretation x then (-1 : R) else 1) * t) ih)
    cases (f 0).eval fullInterpretation x <;>
      cases (xorF m (Fin.tail f)).eval fullInterpretation x <;> simp

private theorem cost_gate2 (w : (fullSignature 2 Bool).Op → ℕ) (f : Bool → Bool → Bool)
    (a b : Formula (fullSignature 2 Bool) k) :
    (gate2 f a b).cost w = a.cost w + b.cost w + w (.fn fun x => f (x 0) (x 1)) := by
  change (∑ j : Fin 2, (![a, b] j).cost w) + w (.fn fun x => f (x 0) (x 1)) = _
  rw [Fin.sum_univ_two]
  rfl

private theorem cost_andF_le :
    ∀ (m : ℕ) (f : Fin m → Formula (fullSignature 2 Bool) k) (c : ℕ),
      (∀ i, (f i).cost WeightedVerifier.gateWeight ≤ c) →
        (andF m f).cost WeightedVerifier.gateWeight ≤ (c + 3) * m + 1
  | 0, _, _, _ => le_rfl
  | m + 1, f, c, hf => by
    rw [andF, cost_gate2]
    have := cost_andF_le m (Fin.tail f) c fun i => hf i.succ
    have h0 := hf 0
    change _ + _ + 3 ≤ _
    nlinarith

private theorem cost_xorF_le :
    ∀ (m : ℕ) (f : Fin m → Formula (fullSignature 2 Bool) k) (c : ℕ),
      (∀ i, (f i).cost WeightedVerifier.gateWeight ≤ c) →
        (xorF m f).cost WeightedVerifier.gateWeight ≤ (c + 3) * m + 1
  | 0, _, _, _ => le_rfl
  | m + 1, f, c, hf => by
    rw [xorF, cost_gate2]
    have := cost_xorF_le m (Fin.tail f) c fun i => hf i.succ
    have h0 := hf 0
    change _ + _ + 3 ≤ _
    nlinarith

end Formulas

/-! ### The verifier of Section 11 -/

section Incidence

variable (n : ℕ)

/-- The guessed bit `v ∈ I`. -/
private abbrev inI (v : Fin n) : Formula (fullSignature 2 Bool) (n + n) := .input (Fin.castAdd n v)

/-- The guessed bit `v ∈ J`. -/
private abbrev inJ (v : Fin n) : Formula (fullSignature 2 Bool) (n + n) := .input (Fin.natAdd n v)

/-- The endpoints of an edge. -/
private noncomputable abbrev ends (e : Edge (Fin n)) : Fin n × Fin n := Quot.out e.val

/-- Acceptance: `I` and `J` are disjoint. -/
private def acceptF : Formula (fullSignature 2 Bool) (n + n) :=
  andF n fun v => gate2 (fun a b => !(a && b)) (inI n v) (inJ n v)

/-- The listed bits: `v ∈ I ∪ J` for a vertex, `e ⊄ I` for an edge, and the parity of
`|J|`. -/
private noncomputable def bitF (j : Fin (n + n.choose 2 + 1)) :
    Formula (fullSignature 2 Bool) (n + n) :=
  Fin.lastCases (xorF n (inJ n))
    (fun i => Sum.elim (fun v => gate2 (· || ·) (inI n v) (inJ n v))
      (fun e => gate2 (fun a b => !(a && b)) (inI n (ends n e).1) (inI n (ends n e).2))
      (inputEquiv n i)) j

/-- The outputs: acceptance, then the listed bits. -/
private noncomputable def outF (j : Fin (n + n.choose 2 + 1 + 1)) :
    Formula (fullSignature 2 Bool) (n + n) :=
  Fin.cons (α := fun _ => Formula (fullSignature 2 Bool) (n + n)) (acceptF n) (bitF n) j

private theorem outF_zero : outF n 0 = acceptF n :=
  rfl

private theorem outF_succ (j : Fin (n + n.choose 2 + 1)) : outF n j.succ = bitF n j :=
  rfl

/-- The weights: the variable of each vertex and edge, and `-1` for the parity. -/
private def incidenceWeight (F : Type*) [Neg F] [One F] (j : Fin (n + n.choose 2 + 1)) :
    Fin (n + n.choose 2) ⊕ F :=
  Fin.lastCases (.inr (-1)) .inl j

/-- **The verifier of Section 11** for `P_n` [Anonymous, Section 11][Anonymous2026MonotoneCNF]: it
guesses vertex sets `I` and `J`, accepts when they are disjoint, and lists the bit `v ∈ I ∪ J`
weighted `x_v` for each vertex, the bit `e ⊄ I` weighted `y_e` for each edge, and the parity of
`|J|` weighted `-1`. -/
noncomputable def incidenceVerifier (F : Type*) [Neg F] [One F] :
    WeightedVerifier F (n + n.choose 2) where
  guesses := n + n
  listed := n + n.choose 2 + 1
  circuit := Circuit.pi fun j => (outF n j).toCircuit
  weight := incidenceWeight n F
  injective a b v ha hb := by
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp_all [incidenceWeight]

variable {n}

/-- The pair of vertex sets `I, J` as the guesses. -/
private def guessEquiv : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin (n + n) → Bool) :=
  (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool).symm.trans
    (finSumFinEquiv.arrowCongr (Equiv.refl Bool))

private theorem guessEquiv_castAdd (p : (Fin n → Bool) × (Fin n → Bool)) (v : Fin n) :
    guessEquiv p (Fin.castAdd n v) = p.1 v := by
  change (Equiv.sumArrowEquivProdArrow _ _ _).symm p (finSumFinEquiv.symm (Fin.castAdd n v)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

private theorem guessEquiv_natAdd (p : (Fin n → Bool) × (Fin n → Bool)) (v : Fin n) :
    guessEquiv p (Fin.natAdd n v) = p.2 v := by
  change (Equiv.sumArrowEquivProdArrow _ _ _).symm p (finSumFinEquiv.symm (Fin.natAdd n v)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- An edge lies inside a vertex set exactly when both of its chosen endpoints do. -/
private theorem inside_iff (x : Fin n → Bool) (e : Edge (Fin n)) :
    Inside x e ↔ x (ends n e).1 = true ∧ x (ends n e).2 = true := by
  have he : e.val = s((ends n e).1, (ends n e).2) := (Quot.out_eq e.val).symm
  simp only [Inside, he, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

/-- Acceptance on `I, J`. -/
private theorem accepts_incidenceVerifier {F : Type*} [Neg F] [One F]
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    (incidenceVerifier n F).accepts (guessEquiv p) = true ↔
      ∀ v, ¬(p.1 v = true ∧ p.2 v = true) := by
  change (Circuit.pi (m := n + n.choose 2 + 1 + 1) fun j =>
    (outF n j).toCircuit).eval fullInterpretation (guessEquiv p)
      (0 : Fin (n + n.choose 2 + 1 + 1)) = true ↔ _
  simp only [Circuit.eval_pi, Formula.eval_toCircuit]
  rw [outF_zero, acceptF, eval_andF]
  refine forall_congr' fun v => ?_
  simp only [eval_gate2, inI, inJ, Formula.eval_input, guessEquiv_castAdd, guessEquiv_natAdd]
  cases p.1 v <;> cases p.2 v <;> simp

/-- The listed bit of input `i` on `I, J`. -/
private theorem bit_incidenceVerifier_castSucc {F : Type*} [Neg F] [One F]
    (p : (Fin n → Bool) × (Fin n → Bool)) (i : Fin (n + n.choose 2)) :
    (incidenceVerifier n F).bit (guessEquiv p) i.castSucc =
      Sum.elim (fun v => p.1 v || p.2 v) (fun e => !decide (Inside p.1 e)) (inputEquiv n i) := by
  change (Circuit.pi (m := n + n.choose 2 + 1 + 1) fun j =>
    (outF n j).toCircuit).eval fullInterpretation (guessEquiv p)
      (i.castSucc.succ : Fin (n + n.choose 2 + 1 + 1)) = _
  simp only [Circuit.eval_pi, Formula.eval_toCircuit]
  rw [outF_succ, bitF, Fin.lastCases_castSucc]
  rcases inputEquiv n i with v | e
  · simp only [Sum.elim_inl, eval_gate2, inI, inJ, Formula.eval_input, guessEquiv_castAdd,
      guessEquiv_natAdd]
  · simp only [Sum.elim_inr, eval_gate2, inI, Formula.eval_input, guessEquiv_castAdd]
    by_cases h : Inside p.1 e
    · rw [(inside_iff p.1 e).1 h |>.1, (inside_iff p.1 e).1 h |>.2, decide_eq_true h]
      rfl
    · rw [decide_eq_false h]
      rw [inside_iff] at h
      cases h1 : p.1 (ends n e).1 <;> cases h2 : p.1 (ends n e).2 <;> simp_all

/-- The sign of the parity bit on `I, J`. -/
private theorem sign_bit_incidenceVerifier_last {F : Type*} [CommRing F]
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    (if (incidenceVerifier n F).bit (guessEquiv p) (Fin.last _) then
      (-1 : MvPolynomial (Fin (n + n.choose 2)) F) else 1) = ∏ v, if p.2 v then -1 else 1 := by
  change (if (Circuit.pi (m := n + n.choose 2 + 1 + 1) fun j =>
    (outF n j).toCircuit).eval fullInterpretation (guessEquiv p)
      ((Fin.last _).succ : Fin (n + n.choose 2 + 1 + 1)) then _ else _) = _
  simp only [Circuit.eval_pi, Formula.eval_toCircuit]
  rw [outF_succ, bitF, Fin.lastCases_last, sign_xorF]
  simp only [inJ, Formula.eval_input, guessEquiv_natAdd]

/-- Expanding `1 - Y_v` over the vertices outside `x` into a sum over the sets `J` disjoint from
`x`, signed by the parity of `|J|`. -/
private theorem prod_eq_sum_disjoint {S : Type*} [CommRing S] (x : Fin n → Bool)
    (Y : Fin n → S) :
    (∏ v, if x v then Y v else 1 - Y v) =
      ∑ J : Fin n → Bool, if ∀ v, ¬(x v = true ∧ J v = true) then
        (∏ v, if x v || J v then Y v else 1) * ∏ v, if J v then -1 else 1 else 0 := by
  have h (J : Fin n → Bool) : (if ∀ v, ¬(x v = true ∧ J v = true) then
      (∏ v, if x v || J v then Y v else 1) * ∏ v, if J v then -1 else 1 else 0) =
      ∏ v, (if ¬(x v = true ∧ J v = true) then (1 : S) else 0) *
        ((if x v || J v then Y v else 1) * if J v then -1 else 1) := by
    rw [prod_mul_distrib, prod_mul_distrib, Fintype.prod_boole, ite_mul, zero_mul, one_mul]
    split_ifs <;> rfl
  simp_rw [h]
  rw [← Fintype.prod_sum (fun v b => (if ¬(x v = true ∧ b = true) then (1 : S) else 0) *
    ((if x v || b then Y v else 1) * if b then -1 else 1))]
  refine prod_congr rfl fun v _ => ?_
  rw [Fintype.sum_bool]
  cases x v <;> simp
  ring

/-- **The value of the verifier is `P_n`**, over every commutative ring
[Anonymous, Section 11][Anonymous2026MonotoneCNF]. -/
theorem value_incidenceVerifier (F : Type*) [CommRing F] :
    (incidenceVerifier n F).value = multilinearExtension fun z => bitVal F (fn n z) := by
  classical
  -- The representative is `P_n` with its variables numbered.
  have hT : (multilinearExtension fun z => bitVal F (fn n z)) =
      rename (inputEquiv n).symm (P (Fin n) F) := by
    rw [P, rename_multilinearExtension]
    congr 1
  rw [hT, ← aeval_X_left_apply (rename _ _), aeval_rename, aeval_P]
  simp only [Function.comp_apply]
  rw [WeightedVerifier.value]
  change ∑ g : Fin (n + n) → Bool, _ = _
  rw [← guessEquiv.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun x => ?_
  rw [prod_eq_sum_disjoint, sum_mul]
  refine Fintype.sum_congr _ _ fun J => ?_
  have hacc := accepts_incidenceVerifier (F := F) (x, J)
  by_cases hd : ∀ v, ¬(x v = true ∧ J v = true)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hacc.2 hd)), ite_eq_left_of_eq_true _ _ (eq_true hd)]
    change ∏ j : Fin (n + n.choose 2 + 1), _ = _
    rw [Fin.prod_univ_castSucc]
    simp only [bit_incidenceVerifier_castSucc]
    have hlast : (if (incidenceVerifier n F).bit (guessEquiv (x, J)) (Fin.last _) then
        Sum.elim X C ((incidenceVerifier n F).weight (Fin.last _)) else 1) =
        ∏ v, if J v then (-1 : MvPolynomial _ F) else 1 := by
      have hw' : (incidenceVerifier n F).weight (Fin.last _) = .inr (-1) := by
        simp [incidenceVerifier, incidenceWeight]
      rw [hw', Sum.elim_inr, map_neg, map_one]
      exact sign_bit_incidenceVerifier_last (x, J)
    rw [hlast]
    have hw (i : Fin (n + n.choose 2)) :
        (incidenceVerifier n F).weight i.castSucc = .inl i := by
      simp [incidenceVerifier, incidenceWeight]
    simp only [hw, Sum.elim_inl]
    have hre : (∏ i : Fin (n + n.choose 2), if Sum.elim (fun v => x v || J v)
        (fun e => !decide (Inside x e)) (inputEquiv n i) then (X i : MvPolynomial _ F) else 1) =
        ∏ w, if Sum.elim (fun v => x v || J v) (fun e => !decide (Inside x e)) w then
          X ((inputEquiv n).symm w) else 1 := by
      rw [← (inputEquiv n).prod_comp]
      simp only [Equiv.symm_apply_apply]
    rw [hre]
    · rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have he : (∏ e : Edge (Fin n), if (!decide (Inside x e)) = true then
          (X ((inputEquiv n).symm (.inr e)) : MvPolynomial _ F) else 1) =
          ∏ e, if Inside x e then 1 else X ((inputEquiv n).symm (.inr e)) := by
        refine prod_congr rfl fun e _ => ?_
        by_cases h : Inside x e
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h), decide_eq_true h]
          rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h), decide_eq_false h]
          rfl
      rw [mul_right_comm]
      exact congrArg₂ (· * ·) rfl he
  · have hna : (incidenceVerifier n F).accepts (guessEquiv (x, J)) = false :=
      Bool.eq_false_iff.2 fun h => hd (hacc.1 h)
    rw [hna, ite_eq_right_of_eq_false _ _ (eq_false hd)]
    simp

/-- **The length of the verifier is `O(N)`**: at most `15 N + 3` on `N = n + n (n - 1) / 2`
bits. -/
theorem length_incidenceVerifier_le (F : Type*) [Neg F] [One F] :
    (incidenceVerifier n F).length ≤ 15 * (n + n.choose 2) + 3 := by
  have hacc : (acceptF n).cost WeightedVerifier.gateWeight ≤ 6 * n + 1 := by
    refine (cost_andF_le n _ 3 fun v => ?_).trans (by nlinarith)
    rw [cost_gate2]
    rfl
  have hpar : (xorF n (inJ n)).cost WeightedVerifier.gateWeight ≤ 3 * n + 1 :=
    (cost_xorF_le n _ 0 fun v => le_rfl).trans (by nlinarith)
  have hbit (i : Fin (n + n.choose 2)) :
      (bitF n i.castSucc).cost WeightedVerifier.gateWeight ≤ 3 := by
    rw [bitF, Fin.lastCases_castSucc]
    rcases inputEquiv n i with v | e <;> simp only [Sum.elim_inl, Sum.elim_inr, cost_gate2] <;>
      exact le_rfl
  have hcost : (incidenceVerifier n F).circuit.program.cost WeightedVerifier.gateWeight ≤
      6 * n + 1 + (3 * (n + n.choose 2) + (3 * n + 1)) := by
    change (Circuit.pi (m := n + n.choose 2 + 1 + 1) fun j =>
      (outF n j).toCircuit).program.cost _ ≤ _
    rw [Circuit.cost_program_pi, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Formula.cost_toCircuit, outF_zero, outF_succ]
    refine Nat.add_le_add hacc (Nat.add_le_add ?_ ?_)
    · calc ∑ i : Fin (n + n.choose 2), (bitF n i.castSucc).cost WeightedVerifier.gateWeight
          ≤ ∑ _i : Fin (n + n.choose 2), 3 := sum_le_sum fun i _ => hbit i
        _ = 3 * (n + n.choose 2) := by simp [mul_comm]
    · rw [bitF, Fin.lastCases_last]
      exact hpar
  rw [WeightedVerifier.length]
  change n + n + _ + (n + n.choose 2 + 1) ≤ _
  omega

end Incidence

/-! ### The projection and the transfer -/

/-- **Lemma 3.4 gives the projection of Section 11.** The verifier of Section 11 has value `P_n`
and length `O(N)`, so sparse completeness projections project `HC_m` with `m = O(N)` onto `P_n`,
each variable on at most one arc. -/
theorem verifierProjection_of_sparseCompletenessProjection {F : Type*} [Field F]
    (h : SparseCompletenessProjection F) : VerifierProjection F := by
  obtain ⟨A, hA⟩ := h
  refine ⟨19 * A, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- On no vertices, `P_0 = 1` is the Hamiltonian cycle sum of the empty matrix.
    refine ⟨0, le_rfl, ⟨fun p => p.1.elim0, fun p => p.1.elim0⟩, ?_⟩
    classical
    change Matrix.hamiltonianCycleSum (_ : Matrix (Fin 0) (Fin 0) (MvPolynomial (Fin 0) F)) =
      (multilinearExtension (fun z : Fin 0 → Bool => bitVal F (fn 0 z)) : MvPolynomial (Fin 0) F)
    simp only [Matrix.hamiltonianCycleSum, Equiv.Perm.isCycleOn_of_subsingleton, Finset.filter_true,
      Fintype.sum_unique, Fin.prod_univ_zero, multilinearExtension, indicatorPoly]
    simp [fn, H]
  · obtain ⟨m, hm, ℓ, hℓ⟩ := hA _ (incidenceVerifier n F)
    refine ⟨m, hm.trans ?_, ℓ, hℓ.trans (value_incidenceVerifier F)⟩
    have hlen := length_incidenceVerifier_le (n := n) F
    have hN : 1 ≤ n + n.choose 2 := by omega
    calc A * ((incidenceVerifier n F).length + 1) ≤ A * (15 * (n + n.choose 2) + 4) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 19 * A * (n + n.choose 2) := by nlinarith

/-! ### Lemma 3.4 -/

/-- A verifier has at most as many gates as gates and wires. -/
theorem WeightedVerifier.size_le_cost {F : Type*} {N : ℕ} (V : WeightedVerifier F N) :
    V.circuit.size ≤ V.circuit.program.cost WeightedVerifier.gateWeight := by
  have : V.circuit.program.cost (fun _ => 1) ≤ V.circuit.program.cost WeightedVerifier.gateWeight :=
    Program.cost_mono _ fun _ => by simp
  rwa [Program.cost_const, one_mul] at this

/-- **Sparse completeness projections hold over every field**, by
`Cslib.Circuits.Circuit.exists_hamiltonianCycleSum_labels` applied to the circuit of the verifier,
with the weights of its listed bits as polynomials: the value of every weighted Boolean verifier of
length `s` is the Hamiltonian cycle sum of arc labels of order at most `148 (s + 1)`, each variable
on at most one arc [OpenAI, Lemma 3.4][OpenAI2026HamiltonianPermanent]. -/
theorem sparseCompletenessProjection (F : Type*) [Field F] : SparseCompletenessProjection F := by
  classical
  refine ⟨148, fun N V => ?_⟩
  obtain ⟨m, hm, lab, hinj, hval⟩ := V.circuit.exists_hamiltonianCycleSum_labels
  let label : Fin m × Fin m → Fin N ⊕ F := fun p =>
    match lab p.1 p.2 with
    | .inl j => V.weight j
    | .inr e => .inr (if e then 1 else 0)
  refine ⟨m, hm.trans ?_, ⟨label, ?_⟩, ?_⟩
  · have := V.size_le_cost
    unfold WeightedVerifier.length
    omega
  · intro p q v hp hq
    simp only [label] at hp hq
    rcases hlp : lab p.1 p.2 with j | e <;> rw [hlp] at hp
    · rcases hlq : lab q.1 q.2 with j' | e' <;> rw [hlq] at hq
      · obtain rfl := V.injective j j' v hp hq
        obtain ⟨h1, h2⟩ := hinj _ _ _ _ j hlp hlq
        exact Prod.ext h1 h2
      · cases hq
    · cases hp
  · rw [show (ArcLabels.matrix ⟨label, _⟩ : Matrix (Fin m) (Fin m) (MvPolynomial (Fin N) F)) =
        Matrix.of fun p q => Sum.elim (fun j => Sum.elim X C (V.weight j))
          (fun e => if e then (1 : MvPolynomial (Fin N) F) else 0) (lab p q) by
      ext p q
      simp only [ArcLabels.matrix, Matrix.of_apply, label]
      rcases lab p q with j | e
      · rfl
      · cases e <;> simp]
    rw [hval]
    rfl

/-- **The projection of Section 11** over every field: `HC_m` with `m = O(N)` projects onto `P_n`,
each variable on at most one arc, by the verifier of Section 11 and Lemma 3.4. -/
theorem verifierProjection (F : Type*) [Field F] : VerifierProjection F :=
  verifierProjection_of_sparseCompletenessProjection (sparseCompletenessProjection F)

/-- **The Section 11 transfer to the single-cycle predicate, conditional on Theorem 1**
[Anonymous, Corollary 6 and Section 11][Anonymous2026MonotoneCNF]. This is not Corollary 6 as
stated in the manuscript: it assumes the bound of Theorem 1 with exponent `δ` over `F`
(`SMLBound`), which is not formalized unconditionally. The verifier, Lemma 3.4 of
[OpenAI][OpenAI2026HamiltonianPermanent] and the rest of the transfer are proved. For every
`0 < γ < δ / 2` and every large `m`, every syntactically multilinear arithmetic circuit over `F`
computing the multilinear representative of `B_m` on `m²` bits has at least `2 ^ ((m²) ^ γ)`
gates. -/
theorem rpow_le_size_cycleFn_of_smlBound {F : Type*} [Field F] {δ γ : ℝ} (hT : SMLBound F δ)
    (hγ : 0 < γ) (hγδ : γ < δ / 2) :
    ∀ᶠ m : ℕ in atTop, ∀ A : Circuit (arithSignature F) (m * m) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (cycleFn m) →
        (2 : ℝ) ^ (((m * m : ℕ) : ℝ) ^ γ) ≤ A.size :=
  rpow_le_size_cycleFn_of_verifierProjection_of_smlBound (verifierProjection F) hT hγ hγδ

end Cslib.Circuits.IncidenceCNF
