/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalCircuit
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Cslib.Computability.Circuit.Boolean.Complexity
import CslibFrontier.Computability.Circuit.MapOp
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Simulation

/-!
# Local classes of pure oracle circuits

The *pure* reductions of Allender and Koucký are circuits of AND and OR gates of fan-in two, NOT
gates and oracle gates; their size is the number of wires and their depth the length of a longest
path [AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]. `pureOracleModel d` is
the class of such circuits of depth at most `d` with one output, as an `OracleModel`, so that
`OracleModel.LocalClass` gives the classes `[q, ℓ, a]` of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 2.5, Definition 11, pp. 13–14] for them.

It differs from `circuitModel` in two ways: the devices have bounded depth, and their size counts
wires, not gates. These are the measures of the constant-depth classes of the source, whose size
for `TC⁰` is the number of wires [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Introduction,
p. 10]. The gates are the De Morgan basis of `Cslib.Circuits.Boolean.signature` with its two
constants, which have no wires, and the oracle gates of `oracleSignature`. AND, OR and NOT are
threshold functions, so a pure oracle circuit is a special threshold oracle circuit; the library
has no threshold oracle circuits, and that inclusion is not stated.

The reductions of the source cut a computation into blocks of about `n ^ ε` bits. Their resource
bounds follow from one statement, `exists_pureCircuit_of_blocks`: it suffices to build, for every
block height `h` and number of levels `t` with `n ≤ 2 ^ (h t)`, a circuit from arbitrary circuits
for the blocks, with `O(t)` levels and `O(n / 2 ^ h + t)` copies of them. At long inputs the blocks
are then oracle gates and `2 ^ h` is about `n ^ ε`; at short inputs they are De Morgan circuits
and `h = 1`; in both cases `t = O(1/ε)`.

## Main definitions

* `Cslib.Circuits.Boolean.pureOracleModel`: pure oracle circuits of depth at most `d`.
* `Cslib.Circuits.Boolean.LocalPureClass`: the local classes `[q, ℓ, a]` of pure oracle circuits
  of depth at most `d` with at most `S` wires.
* `Cslib.Circuits.Boolean.paddedSource`: the sources of one letter of a padded word.

## Main results

* `Cslib.Circuits.Program.queryArityAtMost_iff_cost_eq_zero`: locality as a weighted cost.
* `Cslib.Circuits.Boolean.exists_sourceCircuit`, `exists_deMorganCircuit`: wiring inputs and
  constants, and De Morgan circuits in the oracle basis.
* `Cslib.Circuits.Boolean.exists_pureCircuit_of_blocks`: blockwise constructions meet the resource
  bounds of the pure reductions.
* `Cslib.Circuits.Boolean.localPureClass_of_exists_circuit`: pure oracle circuits of depth
  `O(1/ε)` and `O(n)` wires with `O(n ^ (1 - ε))` oracle gates of fan-in `n ^ ε`, for every `ε`,
  put a language in the local classes.
* `Cslib.Circuits.Boolean.localPureClass_of_one_le`: for `β ≥ 1` one oracle gate on the whole input
  puts every language in `[1, n ^ β, 1]`.
* `Cslib.Circuits.Boolean.exists_pureCircuit_const`, `exists_circuit_of_forall_notMem`: constant
  circuits meet all these bounds.

## References

* [E. Allender and M. Koucký, *Amplifying lower bounds by means of
  self-reducibility*][AllenderKoucky2010]
* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.Circuits

open Boolean

/-- Every oracle gate has fan-in at most `ℓ` exactly when the program costs nothing under the
weight that counts the oracle gates of larger fan-in. -/
theorem Program.queryArityAtMost_iff_cost_eq_zero {n g : ℕ} (p : Program oracleSignature n g)
    (ℓ : ℕ) :
    p.QueryArityAtMost ℓ ↔ (p.cost fun op => if op.queryArity ≤ ℓ then 0 else 1) = 0 := by
  induction p with
  | empty => exact iff_of_true trivial rfl
  | gate p line ih => simp [Program.QueryArityAtMost, ih]

namespace Boolean

/-- **Pure oracle circuits** of depth at most `d` as a model of oracle devices
[AllenderKoucky2010, Section 2.1].

* The size is the number of wires: the total fan-in of the gates.
* The quantity is the number of oracle gates, the cost under `OracleOp.queryWeight`.
* The locality is `Circuit.QueryArityAtMost`, a bound on the fan-in of the oracle gates.
* The adaptivity is `Circuit.depthWith` under `OracleOp.queryWeight`, the largest number of oracle
  gates on a path to the output.

The depth bound `Circuit.depth` counts every gate on a path, including negations and paths that
start at a constant, so it is at least the length of a longest path from an input. -/
@[expose] noncomputable def pureOracleModel (d : ℕ) : OracleModel where
  Device m := {c : Circuit oracleSignature m 1 // c.depth ≤ d}
  eval c O x := c.val.eval (oracleInterpretation O) x 0
  size c := c.val.program.cost OracleOp.arity
  queryCount c := c.val.program.cost OracleOp.queryWeight
  QueryArityAtMost c ℓ := c.val.QueryArityAtMost ℓ
  adaptivity c := c.val.depthWith OracleOp.queryWeight
  queryArityAtMost_mono h hℓ := Circuit.QueryArityAtMost.mono h hℓ

/-- **Local classes of pure oracle circuits**: the promise problem with yes-instances `Yes` and
no-instances `No` is in `[q, ℓ, a]` for pure oracle circuits of depth at most `d` and at most `S`
wires. This is `OracleModel.LocalClass` for `pureOracleModel d`, whose lemmas apply. -/
abbrev LocalPureClass (d : ℕ) (q ℓ a S : ℕ → ℕ) (Yes No : Language Bool) : Prop :=
  (pureOracleModel d).LocalClass q ℓ a S Yes No

/-! ### Building blocks -/

variable {n N a b w : ℕ}

/-- The sources of the bits of letter `k` of a word of `L` letters of `w` bits, and of the letter
`e` for `k` beyond the word. -/
def paddedSource (e : BitString w) (L k : ℕ) : Fin w → Fin (L * w) ⊕ Bool :=
  fun j => if h : k < L then .inl (finProdFinEquiv (⟨k, h⟩, j)) else .inr (e j)

/-- Inside the word, `paddedSource` reads a letter. -/
theorem substitute_paddedSource_of_lt (e : BitString w) {L k : ℕ} (h : k < L)
    (x : BitString (L * w)) : substitute (paddedSource e L k) x = BitString.block x ⟨k, h⟩ :=
  funext fun j => by simp [paddedSource, substitute, h, BitString.block]

/-- Beyond the word, `paddedSource` gives the padding letter. -/
theorem substitute_paddedSource_of_le (e : BitString w) {L k : ℕ} (h : L ≤ k)
    (x : BitString (L * w)) : substitute (paddedSource e L k) x = e :=
  funext fun j => by simp [paddedSource, substitute, h.not_gt]

/-- **Sources.** Some oracle circuit of depth at most one has `N` outputs, each an input or a
constant as `ρ` says, and costs nothing under every weight that vanishes on the constant gates:
it has no wires and no oracle gates. -/
theorem exists_sourceCircuit (ρ : Fin N → Fin n ⊕ Bool) :
    ∃ c : Circuit oracleSignature n N,
      (∀ O x, c.eval (oracleInterpretation O) x = substitute ρ x) ∧ c.depth ≤ 1 ∧
        ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) → c.program.cost f = 0 := by
  refine ⟨(substituteCircuit ρ).mapOp toOracle, fun O x => ?_, ?_, fun f hf => ?_⟩
  · rw [Circuit.eval_mapOp (I := interpretation), eval_substituteCircuit]
  · rw [Circuit.depth_mapOp]
    exact depth_substituteCircuit_le ρ
  · refine (Program.cost_mapOp _ _).trans ((cost_program_substituteCircuit ρ _).trans ?_)
    change f (.base (.const false)) + f (.base (.const true)) = 0
    rw [hf, hf]

/-- **De Morgan circuits.** Every function of bit strings is computed by an oracle circuit without
oracle gates: it costs nothing under every weight that vanishes on the De Morgan operations. -/
theorem exists_deMorganCircuit (g : BitString a → BitString b) :
    ∃ c : Circuit oracleSignature a b, (∀ O x, c.eval (oracleInterpretation O) x = g x) ∧
      ∀ f : OracleOp → ℕ, (∀ op, f (.base op) = 0) → c.program.cost f = 0 := by
  obtain ⟨c, hc⟩ := Interpretation.IsComplete.exists_computes (I := interpretation) g
  refine ⟨c.mapOp toOracle, fun O x => ?_, fun f hf => ?_⟩
  · rw [Circuit.eval_mapOp (I := interpretation), hc]
  · exact (Program.cost_mapOp _ _).trans <|
      (congrArg (fun g => c.program.cost g) (funext fun op => hf op)).trans <|
        (c.program.cost_const 0).trans (Nat.zero_mul _)

/-- **One oracle gate on sources.** Some oracle circuit of depth at most two asks the oracle about
the word of `N` letters that `ρ` forms from inputs and constants. Under every weight that vanishes
on the constant gates it costs what the one oracle gate costs. -/
private theorem exists_queryCircuit (ρ : Fin N → Fin n ⊕ Bool) :
    ∃ c : Circuit oracleSignature n 1,
      (∀ O x, c.eval (oracleInterpretation O) x 0 = O.slice N (substitute ρ x)) ∧ c.depth ≤ 2 ∧
        ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) → c.program.cost f = f (.query N) := by
  obtain ⟨s, hs, hsd, hsc⟩ := exists_sourceCircuit ρ
  refine ⟨(Circuit.oneGate (σ := oracleSignature) (.query N) id).comp s, fun O x => ?_, ?_,
    fun f hf => ?_⟩
  · rw [Circuit.eval_comp, hs, Circuit.eval_oneGate]
    rfl
  · exact (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_oneGate]; omega)
  · rw [Circuit.cost_program_comp, Circuit.cost_program_oneGate, hsc f hf, Nat.zero_add]

/-! ### Constant circuits -/

/-- **Constant circuits meet the bounds of the pure reductions**: they have depth one, no wires and
no oracle gates. -/
theorem exists_pureCircuit_const (O : Language Bool) {d : ℕ} (hd : 1 ≤ d) (z : BitString b)
    {C ε : ℝ} (hC : 0 ≤ C) :
    ∃ c : Circuit oracleSignature n b, c.depth ≤ d ∧
      (c.program.cost OracleOp.arity : ℝ) ≤ C * n ∧
      (c.program.cost OracleOp.queryWeight : ℝ) ≤ C * (n : ℝ) ^ (1 - ε) ∧
      c.QueryArityAtMost ⌊(n : ℝ) ^ ε⌋₊ ∧ ∀ x, c.eval (oracleInterpretation O) x = z := by
  obtain ⟨c, hc, hcd, hcc⟩ := exists_sourceCircuit (n := n) fun j => .inr (z j)
  refine ⟨c, hcd.trans hd, ?_, ?_, ?_, fun x => hc O x⟩
  · rw [hcc _ fun _ => rfl, Nat.cast_zero]
    positivity
  · rw [hcc _ fun _ => rfl, Nat.cast_zero]
    positivity
  · exact (Program.queryArityAtMost_iff_cost_eq_zero _ _).2
      (hcc _ fun _ => ite_eq_left (Nat.zero_le _))

/-- **Lengths without members.** At a length at which `L` has no word, a constant circuit decides
`L` within the bounds of the pure reductions. -/
theorem exists_circuit_of_forall_notMem {O L : Language Bool} {d : ℕ} (hd : 1 ≤ d)
    (hL : ∀ x : BitString n, List.ofFn x ∉ L) {C ε : ℝ} (hC : 0 ≤ C) :
    ∃ c : Circuit oracleSignature n 1, c.depth ≤ d ∧
      (c.program.cost OracleOp.arity : ℝ) ≤ C * n ∧
      (c.program.cost OracleOp.queryWeight : ℝ) ≤ C * (n : ℝ) ^ (1 - ε) ∧
      c.QueryArityAtMost ⌊(n : ℝ) ^ ε⌋₊ ∧
      ∀ x, c.eval (oracleInterpretation O) x 0 = L.slice n x := by
  obtain ⟨c, h₁, h₂, h₃, h₄, h₅⟩ := exists_pureCircuit_const (n := n) O hd (fun _ : Fin 1 => false)
    (ε := ε) hC
  exact ⟨c, h₁, h₂, h₃, h₄, fun x => (congrFun (h₅ x) 0).trans
    (Bool.eq_false_iff.2 fun h => hL x (Language.slice_eq_true_iff.1 h)).symm⟩

/-! ### Blockwise constructions -/

/-- If `n ^ ε ≤ 4 ^ k` then `n ≤ 2 ^ (k ⌈2 / ε⌉)`: blocks of height about `ε log n` need only
`O(1/ε)` levels. -/
private theorem le_two_pow_of_rpow_le {n k : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hk : (n : ℝ) ^ ε ≤ 4 ^ k) : n ≤ 2 ^ (k * ⌈2 / ε⌉₊) := by
  have h2 : (2 : ℝ) ≤ ε * ⌈2 / ε⌉₊ := by
    rw [mul_comm, ← div_le_iff₀ hε]
    exact Nat.le_ceil _
  have : (n : ℝ) ^ 2 ≤ (2 ^ (k * ⌈2 / ε⌉₊)) ^ 2 :=
    calc (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ ≤ (n : ℝ) ^ (ε * ⌈2 / ε⌉₊) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn) h2
      _ = ((n : ℝ) ^ ε) ^ ⌈2 / ε⌉₊ := by rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
      _ ≤ (4 ^ k) ^ ⌈2 / ε⌉₊ := pow_le_pow_left₀ (by positivity) hk _
      _ = _ := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]
        ring
  exact_mod_cast (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this

/-- **Block circuits of a suitable height.** Let the functions `g r` be answered bit by bit by the
oracle on queries of at most `s 2 ^ r` bits, and computed without oracle gates by circuits `E r`.
For every `ε` in `(0, 1)` and length `n ≥ 1` there are a height `h`, with `n ≤ 2 ^ (h t)` for
`t = (s + 1) ⌈2 / ε⌉`, and circuits for the functions `g r` whose depth is bounded, with `O(2 ^ h)`
wires, `O(2 ^ h / n ^ ε)` oracle gates and fan-in at most `n ^ ε` for `r ≤ h`. -/
private theorem exists_blockCircuits {O : Language Bool} {s : ℕ} {m q : ℕ → ℕ}
    (g : ∀ r, BitString (m r) → BitString w) (ρ : ∀ r, Fin w → Fin (q r) → Fin (m r) ⊕ Bool)
    (hρ : ∀ r y j, O.slice (q r) (substitute (ρ r j) y) = g r y j) (hq : ∀ r, q r ≤ s * 2 ^ r)
    (E : ∀ r, Circuit oracleSignature (m r) w) (hE : ∀ r y, (E r).eval (oracleInterpretation O) y =
      g r y) (hE0 : ∀ r (f : OracleOp → ℕ), (∀ op, f (.base op) = 0) → (E r).program.cost f = 0)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ h, 0 < h ∧ n ≤ 2 ^ (h * ((s + 1) * ⌈2 / ε⌉₊)) ∧ 2 ^ h ≤ 2 * n ∧
      ∃ B : ∀ r, Circuit oracleSignature (m r) w,
        (∀ r y, (B r).eval (oracleInterpretation O) y = g r y) ∧
        ∃ M : ℕ, (M : ℝ) * (n : ℝ) ^ ε ≤ 2 * w * (s + 1) * 2 ^ h ∧
          ∀ r ≤ h, (B r).depth ≤ max 2 (max (E 0).depth (E 1).depth) ∧
            (B r).program.cost OracleOp.arity ≤ (w * (s + 1) + (E 0).program.cost OracleOp.arity +
              (E 1).program.cost OracleOp.arity) * 2 ^ h ∧
            (B r).program.cost OracleOp.queryWeight ≤ M ∧
            (B r).program.cost (fun op => if op.queryArity ≤ ⌊(n : ℝ) ^ ε⌋₊ then 0 else 1) = 0 := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hxn : (n : ℝ) ^ ε ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le hn1 hε1.le).trans_eq (Real.rpow_one _)
  by_cases hx : (2 * (s + 1) : ℝ) ^ 2 ≤ (n : ℝ) ^ ε
  · -- Long inputs: oracle gates, with `2 ^ h` about `n ^ ε / (s + 1)`.
    have hs : (0 : ℝ) < s + 1 := by positivity
    obtain ⟨h, hlo, hup⟩ := exists_nat_pow_near (x := (n : ℝ) ^ ε / (s + 1)) (y := 2)
      (by rw [le_div_iff₀ hs]; nlinarith) one_lt_two
    rw [le_div_iff₀ hs] at hlo
    rw [div_lt_iff₀ hs, pow_succ] at hup
    have h2s : (2 * (s + 1) : ℝ) < 2 ^ h := by nlinarith
    have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, pow_zero] at h2s
      linarith
    have h2n : 2 ^ h ≤ n := by
      exact_mod_cast (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_left (Nat.cast_nonneg s))).trans (hlo.trans hxn)
    have hnt : n ≤ 2 ^ (h * ((s + 1) * ⌈2 / ε⌉₊)) := by
      refine (le_two_pow_of_rpow_le hn hε ?_).trans (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left h (Nat.le_mul_of_pos_left _ s.succ_pos)))
      rw [show (4 : ℝ) ^ h = 2 ^ h * 2 ^ h by rw [← mul_pow]; norm_num]
      nlinarith
    choose Q hQ hQd hQc using fun r j => exists_queryCircuit (ρ r j)
    have hcost (r) (f : OracleOp → ℕ) (hf : ∀ v, f (.base (.const v)) = 0) :
        (Circuit.pi (Q r)).program.cost f = w * f (.query (q r)) := by
      rw [Circuit.cost_program_pi, Finset.sum_congr rfl fun j _ => hQc r j f hf, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    refine ⟨h, hh, hnt, h2n.trans (by omega), fun r => Circuit.pi (Q r),
      fun r y => funext fun j => ?_, w, ?_, fun r hr => ?_⟩
    · rw [Circuit.eval_pi]
      exact (hQ r j O y).trans (hρ r y j)
    · linarith [mul_le_mul_of_nonneg_left hup.le (Nat.cast_nonneg (α := ℝ) w)]
    have hqr : q r ≤ s * 2 ^ h :=
      (hq r).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hr))
    refine ⟨(Circuit.depth_pi_le _ (hQd r)).trans (le_max_left _ _), ?_, ?_, ?_⟩
    · rw [hcost r _ fun _ => rfl]
      refine (Nat.mul_le_mul_left w (hqr.trans
        (Nat.mul_le_mul_right _ (show s ≤ s + 1 by omega)))).trans ?_
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [hcost r _ fun _ => rfl, OracleOp.queryWeight_query, mul_one]
    · have : q r ≤ ⌊(n : ℝ) ^ ε⌋₊ := by
        refine Nat.le_floor (le_trans ?_ hlo)
        rw [mul_comm]
        exact_mod_cast hqr.trans (Nat.mul_le_mul_right _ (show s ≤ s + 1 by omega))
      rw [hcost r _ fun _ => ite_eq_left (Nat.zero_le _), OracleOp.queryArity_query,
        ite_eq_left this, mul_zero]
  · -- Short inputs: De Morgan circuits for the blocks of height one.
    rw [not_le] at hx
    have hS : 2 * (s + 1) ≤ 2 ^ (s + 1) :=
      pow_succ' 2 s ▸ Nat.mul_le_mul_left 2 Nat.lt_two_pow_self
    have hnt : n ≤ 2 ^ (1 * ((s + 1) * ⌈2 / ε⌉₊)) := by
      rw [Nat.one_mul]
      refine le_two_pow_of_rpow_le hn hε (hx.le.trans ?_)
      rw [show (4 : ℝ) ^ (s + 1) = (2 ^ (s + 1)) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hS) 2
    refine ⟨1, one_pos, hnt, by omega, E, hE, 0, by rw [Nat.cast_zero, zero_mul]; positivity,
      fun r hr => ⟨?_, ?_, (hE0 r _ fun _ => rfl).le, hE0 r _ fun _ => ite_eq_left (Nat.zero_le _)⟩⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with rfl | rfl <;> omega
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with rfl | rfl <;> omega

/-- **Pure reductions from blockwise constructions.** Let the functions `g r` be answered bit by
bit by the oracle `O` on queries of at most `s 2 ^ r` bits. Fix `K` and a weight bound `R` that
vanishes under weights vanishing on the De Morgan operations. Then there is an `A` such that for
every `ε` in `(0, 1)` there is a `C` for which the following holds at every length `n ≥ 1`.

Suppose that for all `h ≥ 1` and `t` with `n ≤ 2 ^ (h t)` and all circuits `B r` computing `g r`,
of depth at most `D` for `r ≤ h`, some circuit with the property `Φ` has depth at most
`(t + 1) (D + 1) + K` and is made of `N` blocks, with `2 ^ h N ≤ K (n + (t + 1) 2 ^ h)`, and
`O(n)` further gates, in the sense of the cost bound `N M + n R`. Then some circuit with the
property `Φ` has depth at most `A / ε`, at most `C n` wires and at most `C n ^ (1 - ε)` oracle
gates, each of fan-in at most `n ^ ε`. -/
theorem exists_pureCircuit_of_blocks {O : Language Bool} {s K : ℕ} {m q : ℕ → ℕ}
    (g : ∀ r, BitString (m r) → BitString w) (ρ : ∀ r, Fin w → Fin (q r) → Fin (m r) ⊕ Bool)
    (hρ : ∀ r y j, O.slice (q r) (substitute (ρ r j) y) = g r y j) (hq : ∀ r, q r ≤ s * 2 ^ r)
    (R : (OracleOp → ℕ) → ℕ) (hR : ∀ f : OracleOp → ℕ, (∀ op, f (.base op) = 0) → R f = 0) :
    ∃ A : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → 1 ≤ ⌊(A : ℝ) / ε⌋₊ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n v : ℕ) (Φ : Circuit oracleSignature n v → Prop), 1 ≤ n →
        (∀ h t : ℕ, 0 < h → n ≤ 2 ^ (h * t) → ∀ B : ∀ r, Circuit oracleSignature (m r) w,
          (∀ r y, (B r).eval (oracleInterpretation O) y = g r y) →
            ∀ D, (∀ r ≤ h, (B r).depth ≤ D) →
              ∃ c, Φ c ∧ c.depth ≤ (t + 1) * (D + 1) + K ∧
                ∃ N, 2 ^ h * N ≤ K * (n + (t + 1) * 2 ^ h) ∧
                  ∀ f : OracleOp → ℕ, (∀ u, f (.base (.const u)) = 0) → ∀ M,
                    (∀ r ≤ h, (B r).program.cost f ≤ M) → c.program.cost f ≤ N * M + n * R f) →
        ∃ c, c.depth ≤ ⌊(A : ℝ) / ε⌋₊ ∧
          (c.program.cost OracleOp.arity : ℝ) ≤ C * n ∧
          (c.program.cost OracleOp.queryWeight : ℝ) ≤ C * (n : ℝ) ^ (1 - ε) ∧
          c.QueryArityAtMost ⌊(n : ℝ) ^ ε⌋₊ ∧ Φ c := by
  choose E hE hE0 using fun r => exists_deMorganCircuit (g r)
  obtain ⟨D, hD⟩ : ∃ D, D = max 2 (max (E 0).depth (E 1).depth) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = w * (s + 1) + (E 0).program.cost OracleOp.arity +
      (E 1).program.cost OracleOp.arity := ⟨_, rfl⟩
  refine ⟨(3 * (s + 1) + 1) * (D + 1) + K, fun ε hε hε1 => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (s + 1) * ⌈2 / ε⌉₊ := ⟨_, rfl⟩
  have hTε : ((T : ℝ) + 1) * ε ≤ 3 * (s + 1) + 1 := by
    have h : (⌈2 / ε⌉₊ : ℝ) * ε ≤ 3 := by
      have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (a := 2 / ε) (by positivity)).le hε.le
      rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at this
      linarith
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ s + 1 by positivity)
    rw [hT]
    push_cast
    linarith
  have hdepth : (((T + 1) * (D + 1) + K : ℕ) : ℝ) ≤ ((3 * (s + 1) + 1) * (D + 1) + K : ℕ) / ε := by
    rw [le_div_iff₀ hε]
    have h₁ := mul_le_mul_of_nonneg_right hTε (show (0 : ℝ) ≤ D + 1 by positivity)
    have h₂ := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) K) hε1.le
    push_cast
    linarith
  refine ⟨Nat.le_floor (le_trans (Nat.cast_le.2 ?_) hdepth),
    ((K * (2 * T + 3) * (P + 2 * w * (s + 1)) + R OracleOp.arity : ℕ) : ℝ), Nat.cast_nonneg _,
    fun n v Φ hn build => ?_⟩
  · exact le_add_right (Nat.mul_pos T.succ_pos D.succ_pos)
  obtain ⟨h, hh, hnt, h2n, B, hB, M, hM, hBr⟩ :=
    exists_blockCircuits g ρ hρ hq E (fun r => hE r O) hE0 hn hε hε1
  rw [← hT] at hnt
  obtain ⟨c, hc, hcd, N, hN, hcc⟩ := build h T hh hnt B hB D fun r hr => hD ▸ (hBr r hr).1
  have hNn : 2 ^ h * N ≤ K * (2 * T + 3) * n := by
    refine hN.trans ?_
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have := Nat.mul_le_mul_left (T + 1) h2n
    linarith
  refine ⟨c, hcd.trans (Nat.le_floor hdepth), ?_, ?_, ?_, hc⟩
  · have := hcc OracleOp.arity (fun _ => rfl) (P * 2 ^ h) fun r hr => hP ▸ (hBr r hr).2.1
    rw [← Nat.cast_mul, Nat.cast_le]
    have hPN := Nat.mul_le_mul (Nat.le_add_right P (2 * w * (s + 1))) hNn
    exact this.trans (by linarith)
  · have := hcc OracleOp.queryWeight (fun _ => rfl) M fun r hr => (hBr r hr).2.2.1
    rw [hR _ fun _ => rfl, mul_zero, add_zero] at this
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hn0 ε)
    rw [mul_assoc, ← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one]
    have h₁ : (c.program.cost OracleOp.queryWeight : ℝ) ≤ N * M := by exact_mod_cast this
    have h₂ : (2 : ℝ) ^ h * N ≤ (K * (2 * T + 3) : ℕ) * n := by exact_mod_cast hNn
    have h₃ : ((K * (2 * T + 3) * (2 * w * (s + 1)) : ℕ) : ℝ) ≤
        (K * (2 * T + 3) * (P + 2 * w * (s + 1)) + R OracleOp.arity : ℕ) :=
      Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _))
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right h₃ hn0.le))
    rw [Nat.cast_mul _ (2 * w * (s + 1))]
    push_cast at h₂ ⊢
    linarith [mul_le_mul_of_nonneg_left hM (N.cast_nonneg : (0 : ℝ) ≤ N),
      mul_le_mul_of_nonneg_left h₂ (show (0 : ℝ) ≤ 2 * w * (s + 1) by positivity)]
  · refine (Program.queryArityAtMost_iff_cost_eq_zero _ _).2 (Nat.le_zero.1 ?_)
    refine (hcc _ (fun _ => ite_eq_left (Nat.zero_le _)) 0 fun r hr => (hBr r hr).2.2.2.le).trans ?_
    rw [hR _ fun _ => ite_eq_left (Nat.zero_le _)]
    simp

/-! ### From reductions to local classes -/

/-- **Pure reductions give local classes.** Suppose one oracle `O` and, for each `ε` in `(0, 1)`,
a constant `C` are such that at every input length `n` a pure oracle circuit of depth at most
`⌊A / ε⌋`, with at most `C n` wires and at most `C n ^ (1 - ε)` oracle gates, each of fan-in at
most `⌊n ^ ε⌋`, decides `L` under `O`. Then, with the same `A` and, for each `β` in `(0, 1)`, some
`C`, the language `L` is in `[C n ^ (1 - β), n ^ β, A / β]` for pure oracle circuits of depth at
most `A / β` with at most `C n` wires, all bounds rounded down. -/
theorem localPureClass_of_exists_circuit {O L : Language Bool} {A : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ n : ℕ, ∃ c : Circuit oracleSignature n 1,
      c.depth ≤ ⌊(A : ℝ) / ε⌋₊ ∧
      (c.program.cost OracleOp.arity : ℝ) ≤ C * n ∧
      (c.program.cost OracleOp.queryWeight : ℝ) ≤ C * (n : ℝ) ^ (1 - ε) ∧
      c.QueryArityAtMost ⌊(n : ℝ) ^ ε⌋₊ ∧
      ∀ x, c.eval (oracleInterpretation O) x 0 = L.slice n x)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, LocalPureClass ⌊(A : ℝ) / β⌋₊
      (fun n => ⌊C * (n : ℝ) ^ (1 - β)⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)
      (fun _ => ⌊(A : ℝ) / β⌋₊) (fun n => ⌊C * n⌋₊) L Lᶜ := by
  obtain ⟨C, hC⟩ := h β hβ hβ1
  refine ⟨C, O, fun n => ?_⟩
  obtain ⟨c, hdepth, hwires, hcount, harity, heval⟩ := hC n
  refine ⟨⟨c, hdepth⟩, Nat.le_floor hwires, Nat.le_floor hcount, harity,
    (c.depthWith_le_depth fun op => ?_).trans hdepth, fun x hx => ?_, fun x hx => ?_⟩
  · cases op <;> simp
  · exact (heval x).trans (Language.slice_eq_true_iff.2 hx)
  · exact (heval x).trans (Bool.eq_false_iff.2 fun hm => hx (Language.slice_eq_true_iff.1 hm))

/-- **Queries as long as the input.** For `β ≥ 1` every language `L` is in `[1, n ^ β, 1]` for pure
oracle circuits of depth at most one with at most `n` wires: the oracle is `L` itself, and one
oracle gate reads the whole input. -/
theorem localPureClass_of_one_le (L : Language Bool) {β : ℝ} (hβ : 1 ≤ β) :
    LocalPureClass 1 (fun _ => 1) (fun n => ⌊(n : ℝ) ^ β⌋₊) (fun _ => 1) (fun n => n) L Lᶜ := by
  refine ⟨L, fun n => ?_⟩
  have hn : n ≤ ⌊(n : ℝ) ^ β⌋₊ := by
    refine Nat.le_floor ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero]
      exact Real.rpow_nonneg le_rfl β
    · exact Real.self_le_rpow_of_one_le (Nat.one_le_cast.2 hn) hβ
  let c : Circuit oracleSignature n 1 := Circuit.oneGate (σ := oracleSignature) (.query n) id
  have hcost (f : OracleOp → ℕ) : c.program.cost f = f (.query n) :=
    Circuit.cost_program_oneGate _ _ _
  have hd : c.depth ≤ 1 := (Circuit.depth_oneGate _ _).le
  refine ⟨⟨c, hd⟩, (hcost OracleOp.arity).le, (hcost OracleOp.queryWeight).le, ?_,
    (c.depthWith_le_depth fun op => by cases op <;> simp).trans hd,
    fun x hx => Language.slice_eq_true_iff.2 hx,
    fun x hx => Bool.eq_false_iff.2 fun hm => hx (Language.slice_eq_true_iff.1 hm)⟩
  exact (Program.queryArityAtMost_iff_cost_eq_zero _ _).2 ((hcost _).trans (ite_eq_left hn))

end Boolean

end Cslib.Circuits
