/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwoChain
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Slowdown
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Input
import CslibFrontier.Tactic.EncLen

/-!
# Time–space simulations in nondeterministic time, up to the golden ratio

Suppose nondeterministic linear time is in deterministic time `O(n ^ (p / q))`, with `p / q` below
the golden ratio. Then there are positive `x` and `y` with `y / x < q / p` such that every problem
decided in time `(n + 1) ^ (N x)` and space `(n + 1) ^ N` is in nondeterministic time
`(n + 1) ^ (N y)`, for every `N > 0`
(`Cslib.Complexity.exists_TISP_succ_pow_subset_NTIME_succ_pow`). With a fast machine for a problem
such as satisfiability, which puts a larger nondeterministic time class into the same time–space
class, this contradicts the nondeterministic time hierarchy.

The proof improves one such simulation into a better one, starting from `x = y = 1`. Let every
`TISP((n + 1) ^ (N x), (n + 1) ^ N)` be in `NTIME((n + 1) ^ (N y))`, and let a machine run in time
`(n + 1) ^ (N x')` and space `(n + 1) ^ N`. Its instance is padded to length `R ≈ (n + 1) ^ N`, and
its run is cut into blocks of about `R ^ e` steps, where `e = N₁ x - K` for an absolute constant
`K` and a large `N₁`. A claim that a bit of the configuration after a block is wrong is decided by
simulating the block, in time `R ^ (N₁ x)` and polynomial space of fixed degree in the length of
the claim, so by assumption in nondeterministic time `R ^ (N₁ y)`. With `x' = e + N₁ y - 1`, about
`(n + 1) ^ (N (N₁ y - 1))` blocks cover the run, and guessing the configurations between them
puts the problem in `Σ₂TIME((n + 1) ^ (N N₁ y))`
(`Cslib.Complexity.mem_SigmaTwoTIME_of_chain_of_mem_NTIME`). The slowdown lemma turns this into
`NTIME((n + 1) ^ (N y'))` with `y' = ⌈N₁ y p / q⌉`. For `N₁` large the ratio `y' / x'` is close to
`c y / (x + y)` with `c = p / q`, which is below `y / x` by a fixed amount as long as
`y / x ≥ 1 / c` and `c ^ 2 < c + 1`.

This is the induction of Fortnow and van Melkebeek, as in [van Melkebeek, Lemma 4.1]
[VanMelkebeek2007]: the exponents `α` of its recurrence `α' = c α / (1 + α)` are the ratios `y / x`
here. The survey states it for machines with random access, subpolynomial space and the weaker
hypothesis that nondeterministic linear time is in co-nondeterministic time `n ^ c`; here the
machines are multitape machines, the space is polynomial, and the hypothesis is deterministic.

## Main results

* `Cslib.Complexity.exists_TISP_succ_pow_subset_NTIME_succ_pow`: the simulation.

## References

* [D. van Melkebeek, *A Survey of Lower Bounds for Satisfiability and Related Problems*]
  [VanMelkebeek2007]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal

/-! ### Steps of the simulation of a machine on a word, within a bound on the configuration -/

/-- A parameter of the simulation: the input of the simulated machine, and a bound in unary on the
length of its configurations. -/
private abbrev eParam : List Bool × ℕ ↪ List Bool := encProd encBits encUnary

/-- A state of the simulation: a configuration of the universal machine and its output. -/
private abbrev eState : SCfg × List ℕ ↪ List Bool := encProd eCfg (encList encUnary)

/-- A claim that a bit is wrong: a parameter, a state, a position and the claimed bit. -/
private abbrev eClaim :
    (List Bool × ℕ) × ((SCfg × List ℕ) × (ℕ × List Bool)) ↪ List Bool :=
  encProd eParam (encProd eState (encProd encUnary encBits))

/-- The input of the simulated machine, read from the word of the parameter. -/
private def wordLook (q : (List Bool × ℕ) × ℕ) : Option ℕ :=
  inputSymbol (q.1.1.map eBit) q.2

private theorem wordLook_polyTime : ComputableInPolyTime wordLook (encProd eParam encNat) eSym := by
  have hw : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1.1) (encProd eParam encNat)
      encBits := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hq : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.2) (encProd eParam encNat)
      encNat := ComputableInPolyTime.snd _ _
  have hread := ComputableInPolyTime.listGetElem?_binary_with
    (ComputableInPolyTime.bitsToList.comp hw) (ComputableInPolyTime.binary_sub' hq (.const 1))
  have hmap : ComputableInPolyTime (Option.map eBit) (encSilentOption encBool) eSym :=
    ComputableInPolyTime.of_finite _
  have hzero : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => decide (q.2 = 0))
      (encProd eParam encNat) encBool := by fun_prop
  refine (hzero.ite (.const none) (hmap.comp hread)).of_enc_eq fun q => ?_
  simp only [wordLook, inputSymbol, Function.comp_apply, List.head?_drop, List.getElem?_map]
  split_ifs <;> simp_all

/-- One step of the simulation of the description `d` on the word of the parameter `p`, taken only
if the new state is encoded within `p.2` bits. -/
private def guardStep (d : Desc) (p : List Bool × ℕ) (s : SCfg × List ℕ) : SCfg × List ℕ :=
  if (eState (lookStep d wordLook p s)).length ≤ p.2 then lookStep d wordLook p s else s

private lemma length_iterate_guardStep_le (d : Desc) (p : List Bool × ℕ) (s : SCfg × List ℕ)
    (k : ℕ) : (eState ((guardStep d p)^[k] s)).length ≤ max (eState s).length p.2 := by
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize (guardStep d p)^[k] s = c at ih ⊢
    unfold guardStep
    split_ifs with h
    · exact h.trans (le_max_right _ _)
    · exact ih

private lemma iterate_guardStep_eq {d : Desc} {p : List Bool × ℕ} {s : SCfg × List ℕ}
    (h : ∀ j, (eState ((lookStep d wordLook p)^[j] s)).length ≤ p.2) (k : ℕ) :
    (guardStep d p)^[k] s = (lookStep d wordLook p)^[k] s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := h (k + 1)
    rw [Function.iterate_succ_apply'] at hk
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, guardStep, ite_eq_left hk]

/-- The cost of a step with the oracle `wordLook` of degree `dL`, and the length of its result,
within a power of the length of the arguments. -/
private lemma lookStep_cost_le (d : Desc) (dL c : ℕ)
    (hc : ∀ x : (List Bool × ℕ) × (SCfg × List ℕ),
      (eState (lookStep d wordLook x.1 x.2)).length ≤
        c * ((encProd eParam eState x).length + lookStepTime d wordLook
          (fun q => ((encProd eParam encNat q).length + 1) ^ dL)
          (fun q => ((encProd eParam encNat q).length + 1) ^ dL) x + 1))
    (x : (List Bool × ℕ) × (SCfg × List ℕ)) :
    lookStepTime d wordLook (fun q => ((encProd eParam encNat q).length + 1) ^ dL)
        (fun q => ((encProd eParam encNat q).length + 1) ^ dL) x ≤
      (2 ^ (dL + 1) + (d.table.length + 1) * ((eDesc d).length + 1) *
        (4 * (eDesc d).length + 12) + 3) * ((encProd eParam eState x).length + 1) ^ (dL + 2) ∧
    (eState (lookStep d wordLook x.1 x.2)).length ≤
      c * ((2 ^ (dL + 1) + (d.table.length + 1) * ((eDesc d).length + 1) *
        (4 * (eDesc d).length + 12) + 3 + 2) *
          ((encProd eParam eState x).length + 1) ^ (dL + 2)) := by
  set D := (eDesc d).length with hD
  set W := d.table.length with hW
  set C₀ := 2 ^ (dL + 1) + (W + 1) * (D + 1) * (4 * D + 12) + 3 with hC₀
  set n := (encProd eParam eState x).length with hn
  set X := (n + 1) ^ (dL + 2) with hX
  have hnX : n + 1 ≤ X := Nat.le_self_pow (by omega) _
  have hsqX : (n + 1) ^ 2 ≤ X := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hsplit : n = 2 * (eParam x.1).length + 1 + (eState x.2).length := by
    rw [hn, length_encProd]
  have hstate : (eState x.2).length =
      2 * (eCfg x.2.1).length + 1 + (encList encUnary x.2.2).length := by
    rw [length_encProd]
  have hcfg : (encNat x.2.1.inputPos).length ≤ (eCfg x.2.1).length ∧
      x.2.1.workTapes.length ≤ (eCfg x.2.1).length := by
    have h1 := length_le_length_encList eTape x.2.1.workTapes
    constructor <;> enc_len [eCfg_apply]
  have hword : x.1.1.length ≤ (eParam x.1).length ∧ x.1.2 ≤ (eParam x.1).length := by
    rw [length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
    omega
  have houts : x.2.2.length ≤ (encList encUnary x.2.2).length :=
    length_le_length_encList encUnary x.2.2
  have hquery : (encProd eParam encNat (x.1, x.2.1.inputPos)).length ≤ 2 * n := by
    rw [length_encProd]
    dsimp only
    omega
  have hsym : (eSym (wordLook (x.1, x.2.1.inputPos))).length ≤ 3 * n + 1 := by
    have h1 := length_inputSymbol_le (x.1.1.map eBit) x.2.1.inputPos
    have h2 : (encList encUnary (x.1.1.map eBit)).length ≤ (x.1.1.map eBit).length * 3 :=
      length_encList_le encUnary _ (b := 1) fun a ha => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
        cases b <;> simp only [encUnary_apply, List.length_replicate] <;> decide
    rw [List.length_map] at h2
    exact h1.trans (by omega)
  have hctx : (eWCtx ((d, x.2.1), wordLook (x.1, x.2.1.inputPos))).length + 1 ≤
      (4 * D + 12) * (n + 1) := by
    have : (eWCtx ((d, x.2.1), wordLook (x.1, x.2.1.inputPos))).length + 1 ≤
        4 * D + 12 + 5 * n := by
      enc_len [eWCtx]
    nlinarith only [this]
  have hw : wTime ((d, x.2.1), wordLook (x.1, x.2.1.inputPos)) ≤
      ((W + 1) * (D + 1) * (4 * D + 12) + 1) * (n + 1) ^ 2 := by
    have h1 : x.2.1.workTapes.length + d.table.length + 1 ≤ (W + 1) * (n + 1) := by
      have : x.2.1.workTapes.length ≤ n := by omega
      nlinarith only [this]
    have h2 : ((encNat x.2.1.inputPos).length + 1) ^ 2 ≤ (n + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul h1 (le_refl (D + 1))) hctx
    refine (Nat.add_le_add h3 h2).trans (le_of_eq ?_)
    ring
  have htime : lookStepTime d wordLook
      (fun q => ((encProd eParam encNat q).length + 1) ^ dL)
      (fun q => ((encProd eParam encNat q).length + 1) ^ dL) x ≤ C₀ * X := by
    have h1 : ((encProd eParam encNat (x.1, x.2.1.inputPos)).length + 1) ^ dL ≤
        2 ^ dL * X := by
      refine (Nat.pow_le_pow_left (show _ ≤ 2 * (n + 1) by omega) dL).trans ?_
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have h2 := hw.trans (Nat.mul_le_mul_left _ hsqX)
    have h3 : x.2.2.length + 1 ≤ X := le_trans (by omega) hnX
    unfold lookStepTime
    rw [hC₀, pow_succ]
    linarith
  refine ⟨htime, (hc x).trans (Nat.mul_le_mul_left c ?_)⟩
  have hX1 : 1 ≤ X := le_trans (by omega) hnX
  nlinarith only [htime, hX1, hnX]

/-- The time of a guarded step, from the bounds on the pieces of the cost. -/
private lemma guard_time_arith {n L len bd P Q I X C₀ c Y : ℕ} (hn : n + 1 ≤ X)
    (hL : L ≤ C₀ * X) (hlen : len ≤ c * ((C₀ + 2) * X)) (hbd : bd ≤ n) (hP : P ≤ n)
    (hQ : Q = 2 * len + 1 + bd) (hI : I ≤ n + L) (hXY : X ≤ Y) (hX2 : X ^ 2 ≤ Y) :
    n + (n + L + len + (n + P) + (Q + 1) ^ 2 + I) ≤
      (5 + 2 * C₀ + c * (C₀ + 2) + (2 * c * (C₀ + 2) + 3) ^ 2) * (Y + 1) := by
  have hX1 : 1 ≤ X := le_trans (Nat.succ_pos _) hn
  have hU : Q + 1 ≤ (2 * c * (C₀ + 2) + 3) * X := by
    rw [hQ]
    nlinarith only [hlen, hbd, hn, hX1]
  have hU2 : (Q + 1) ^ 2 ≤ (2 * c * (C₀ + 2) + 3) ^ 2 * Y :=
    calc (Q + 1) ^ 2 ≤ ((2 * c * (C₀ + 2) + 3) * X) ^ 2 := Nat.pow_le_pow_left hU 2
      _ = (2 * c * (C₀ + 2) + 3) ^ 2 * X ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hX2
  have hL' : C₀ * X ≤ C₀ * Y := Nat.mul_le_mul_left _ hXY
  have hlen' : c * ((C₀ + 2) * X) ≤ c * ((C₀ + 2) * Y) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hXY)
  nlinarith only [hn, hL, hL', hlen, hlen', hbd, hP, hI, hU2, hXY]

/-- The space of a guarded step, from the bounds on the pieces of the cost. -/
private lemma guard_space_arith {n L len bd P Q I X C₀ c Y : ℕ} (hn : n + 1 ≤ X)
    (hL : L ≤ C₀ * X) (hlen : len ≤ c * ((C₀ + 2) * X)) (hbd : bd ≤ n) (hP : P ≤ n)
    (hQ : Q = 2 * len + 1 + bd) (hI : I ≤ n + L) (hXY : X ≤ Y) (hX2 : X ^ 2 ≤ Y) :
    n + (n + L + len + (n + P) + (Q + 1) + I) ≤
      (5 + 2 * C₀ + c * (C₀ + 2) + (2 * c * (C₀ + 2) + 3) ^ 2) * (Y + 1) := by
  have h1 := guard_time_arith hn hL hlen hbd hP hQ hI hXY hX2
  have h2 : Q + 1 ≤ (Q + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  nlinarith only [h1, h2]

/-- A guarded step is computable within a fixed degree, which does not depend on the simulated
machine. -/
private theorem exists_guardStep_inO : ∃ k, ∀ d : Desc,
    ComputableInO (fun x : (List Bool × ℕ) × (SCfg × List ℕ) => (x.1, guardStep d x.1 x.2))
      (encProd eParam eState) (encProd eParam eState)
      (fun x => ((encProd eParam eState x).length + 1) ^ k)
      fun x => ((encProd eParam eState x).length + 1) ^ k := by
  obtain ⟨dL, eL, hL⟩ := wordLook_polyTime.exists_degree
  refine ⟨4 * (dL + 2), fun d => ?_⟩
  have hstep := lookStep_inO d wordLook hL.inO
  have hlen := ComputableInO.lengthUnary.comp' (hstep.of_enc_eq (encC := encBits)
    (g := fun x => eState (lookStep d wordLook x.1 x.2)) fun _ => by rw [encBits_apply])
  have hbound := (ComputableInO.snd encBits encUnary).comp' (ComputableInO.fst eParam eState)
  have hle := ComputableInO.unaryLe.comp' (hlen.prod hbound)
  have h := (ComputableInO.fst eParam eState).prod
    (hle.ite hstep (ComputableInO.snd eParam eState))
  obtain ⟨c, hc⟩ := hstep.length_le
  set C₀ := 2 ^ (dL + 1) + (d.table.length + 1) * ((eDesc d).length + 1) *
    (4 * (eDesc d).length + 12) + 3 with hC₀
  -- the parts of an argument
  have hparts (x : (List Bool × ℕ) × (SCfg × List ℕ)) :
      x.1.2 ≤ (encProd eParam eState x).length ∧
        (encProd encBits encUnary x.1).length ≤ (encProd eParam eState x).length := by
    have h1 : x.1.2 ≤ (eParam x.1).length := by
      rw [length_encProd, encBits_apply, encUnary_apply, List.length_replicate]; omega
    have h2 : (encProd eParam eState x).length =
        2 * (eParam x.1).length + 1 + (eState x.2).length := length_encProd _ _ _
    exact ⟨by omega, by change (eParam x.1).length ≤ _; omega⟩
  have hXY (n : ℕ) : (n + 1) ^ (dL + 2) ≤ (n + 1) ^ (4 * (dL + 2)) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hX2 (n : ℕ) : ((n + 1) ^ (dL + 2)) ^ 2 ≤ (n + 1) ^ (4 * (dL + 2)) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hite (x : (List Bool × ℕ) × (SCfg × List ℕ)) {A : Prop} [Decidable A] {L : ℕ} :
      (if A then (encProd eParam (encProd eCfg (encList encUnary)) x).length + L
        else (encProd eParam eState x).length) ≤ (encProd eParam eState x).length + L := by
    split_ifs
    · exact le_rfl
    · exact Nat.le_add_right _ _
  have hQ (len bd : ℕ) : (encProd encUnary encUnary (len, bd)).length = 2 * len + 1 + bd := by
    rw [length_encProd, encUnary_apply, encUnary_apply, List.length_replicate,
      List.length_replicate]
  refine (h.of_enc_eq (g := fun x => (x.1, guardStep d x.1 x.2))
    (encC := encProd eParam eState) fun x => by
      simp only [guardStep, decide_eq_true_eq]).mono
    (5 + 2 * C₀ + c * (C₀ + 2) + (2 * c * (C₀ + 2) + 3) ^ 2) (fun x => ?_) fun x => ?_
  · obtain ⟨htime, hnew⟩ := lookStep_cost_le d dL c hc x
    exact guard_time_arith (Nat.le_self_pow (by omega) _) htime hnew (hparts x).1 (hparts x).2
      (hQ _ _) (hite x) (hXY _) (hX2 _)
  · obtain ⟨htime, hnew⟩ := lookStep_cost_le d dL c hc x
    exact guard_space_arith (Nat.le_self_pow (by omega) _) htime hnew (hparts x).1 (hparts x).2
      (hQ _ _) (hite x) (hXY _) (hX2 _)

/-! ### The claims about a block of steps -/

/-- The number of steps of a block, `2 ^ (e |R + 1|) - 1` for the bound `R = p.2`: at least `R ^ e`,
and written in binary by `e |R + 1|` ones. -/
private def blockLen (e : ℕ) (p : List Bool × ℕ) : ℕ :=
  ofBits (List.replicate (e * (p.2 + 1).size) true)

/-- A block of guarded steps. -/
private def blockStep (d : Desc) (e : ℕ) (x : (List Bool × ℕ) × (SCfg × List ℕ)) :
    SCfg × List ℕ :=
  (guardStep d x.1)^[blockLen e x.1] x.2

private lemma ofBits_replicate_true_add_one (n : ℕ) :
    ofBits (List.replicate n true) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ofBits, List.foldr_cons, ← ofBits, Nat.bit_val, pow_succ,
      Bool.toNat_true]
    omega

private lemma blockLen_bounds {e : ℕ} (he : 0 < e) (p : List Bool × ℕ) :
    p.2 ^ e ≤ blockLen e p ∧ blockLen e p + 1 ≤ 2 ^ e * (p.2 + 1) ^ e := by
  have h := ofBits_replicate_true_add_one (e * (p.2 + 1).size)
  rw [Nat.mul_comm, pow_mul, Nat.mul_comm] at h
  change blockLen e p + 1 = _ at h
  have hlow : p.2 + 2 ≤ 2 ^ (p.2 + 1).size := Nat.lt_size_self (p.2 + 1)
  have hhigh : 2 ^ (p.2 + 1).size ≤ 2 * (p.2 + 1) := by
    have := (polynomialPaddingPower_bounds 1 p.2).2
    simpa using this
  refine ⟨?_, ?_⟩
  · have h1 : p.2 ^ e < (p.2 + 2) ^ e := Nat.pow_lt_pow_left (by omega) he.ne'
    have h2 := Nat.pow_le_pow_left hlow e
    omega
  · rw [h, ← mul_pow]
    exact Nat.pow_le_pow_left hhigh e

private theorem wrongBit_polyTime : ComputableInPolyTime
    (fun y : (SCfg × List ℕ) × (ℕ × List Bool) =>
      decide (((delimit (eState y.1) ++ [true]).drop y.2.1).take 1 ≠ y.2.2))
    (encProd eState (encProd encUnary encBits)) encBool := by
  have hw : ComputableInPolyTime (fun y : (SCfg × List ℕ) × (ℕ × List Bool) => eState y.1)
      (encProd eState (encProd encUnary encBits)) encBits :=
    (ComputableInPolyTime.fst eState (encProd encUnary encBits)).of_enc_eq fun _ => rfl
  have hj : ComputableInPolyTime (fun y : (SCfg × List ℕ) × (ℕ × List Bool) => y.2.1)
      (encProd eState (encProd encUnary encBits)) encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hc : ComputableInPolyTime (fun y : (SCfg × List ℕ) × (ℕ × List Bool) => y.2.2)
      (encProd eState (encProd encUnary encBits)) encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hframed : ComputableInPolyTime
      (fun y : (SCfg × List ℕ) × (ℕ × List Bool) => delimit (eState y.1) ++ [true])
      (encProd eState (encProd encUnary encBits)) encBits := by fun_prop
  have hbit : ComputableInPolyTime
      (fun y : (SCfg × List ℕ) × (ℕ × List Bool) =>
        ((delimit (eState y.1) ++ [true]).drop y.2.1).take 1)
      (encProd eState (encProd encUnary encBits)) encBits := by fun_prop
  fun_prop

/-- The `k`th power of a doubled length, within a power of the length plus one. -/
private lemma pow_double_le {m k K : ℕ} (hk : k ≤ K) : (2 * m + 2) ^ k ≤ 2 ^ k * (m + 1) ^ K := by
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hk)

/-- The cost of the iteration of a block, in the length `m` of a claim. -/
private lemma block_term_le {m e k₀ K ℓ n : ℕ} (hK : k₀ + 2 ≤ K)
    (hlen : ℓ + 1 ≤ 2 ^ e * (m + 1) ^ e) (hn : n ≤ e * (m + 1)) :
    (ℓ + 1) * ((2 * m + 2) ^ k₀ + (2 * m + 1) + (n + 1) ^ 2) ≤
      2 ^ e * (2 ^ k₀ + 2 + (e + 1) ^ 2) * (m + 1) ^ (e + K) := by
  have a1 : (2 * m + 2) ^ k₀ ≤ 2 ^ k₀ * (m + 1) ^ (k₀ + 2) := pow_double_le (by omega)
  have a2 : 2 * m + 1 ≤ 2 * (m + 1) ^ (k₀ + 2) := by
    have : m + 1 ≤ (m + 1) ^ (k₀ + 2) := Nat.le_self_pow (by omega) _
    omega
  have a3 : (n + 1) ^ 2 ≤ (e + 1) ^ 2 * (m + 1) ^ (k₀ + 2) := by
    have : n + 1 ≤ (e + 1) * (m + 1) := by nlinarith
    refine (Nat.pow_le_pow_left this 2).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have a4 : (m + 1) ^ e * (m + 1) ^ (k₀ + 2) ≤ (m + 1) ^ (e + K) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  calc _ ≤ (2 ^ e * (m + 1) ^ e) * ((2 ^ k₀ + 2 + (e + 1) ^ 2) * (m + 1) ^ (k₀ + 2)) :=
        Nat.mul_le_mul hlen (by rw [Nat.add_mul, Nat.add_mul]; omega)
    _ = 2 ^ e * (2 ^ k₀ + 2 + (e + 1) ^ 2) * ((m + 1) ^ e * (m + 1) ^ (k₀ + 2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ a4

/-- The time of the test of a claim, from the bounds on its parts. -/
private lemma claim_time_arith {m Y P cnt rep blk st tst a b c e f : ℕ}
    (hP : P ≤ m) (hY : m + 1 ≤ Y) (hcnt : cnt ≤ a * Y) (hrep : rep ≤ e * Y) (hblk : blk ≤ b * Y)
    (hst : st ≤ 2 * m + 1) (htst : tst ≤ f * Y) :
    m + (m + P) + cnt + rep + (m + m) + blk + st + m + tst ≤
      (40 + a + b + c + 2 * e + f) * (Y + 1) := by
  nlinarith [Nat.zero_le (c * Y), Nat.zero_le (e * Y)]

/-- The space of the test of a claim, from the bounds on its parts. -/
private lemma claim_space_arith {m Y P cnt rep pw bits st tst a b c e f : ℕ}
    (hP : P ≤ m) (hY : m + 1 ≤ Y) (hcnt : cnt ≤ a * Y) (hrep : rep ≤ e * Y) (hpw : pw ≤ c * Y)
    (hbits : bits ≤ e * Y) (hst : st ≤ 2 * m + 1) (htst : tst ≤ f * Y) :
    m + (m + P) + cnt + rep + (m + m) + pw + (2 * m + 1) + bits + st + m + tst ≤
      (40 + a + b + c + 2 * e + f) * (Y + 1) := by
  nlinarith [Nat.zero_le (b * Y), Nat.zero_le (e * Y)]

/-- Iterating the guarded step on a pair keeps the first component. -/
private lemma iterate_guardStep_pair (d : Desc) (k : ℕ) (p : List Bool × ℕ)
    (s : SCfg × List ℕ) :
    (fun z : (List Bool × ℕ) × (SCfg × List ℕ) => (z.1, guardStep d z.1 z.2))^[k] (p, s) =
      (p, (guardStep d p)^[k] s) := by
  have h : Function.Semiconj (Prod.mk p) (guardStep d p)
      (fun z => (z.1, guardStep d z.1 z.2)) := fun _ => rfl
  exact (h.iterate_right k s).symm

/-- The state after any number of steps fits in the code of the claim. -/
private lemma length_iterate_claim_le (d : Desc)
    (x : (List Bool × ℕ) × ((SCfg × List ℕ) × (ℕ × List Bool))) (k : ℕ) :
    (encProd eParam eState (x.1, (guardStep d x.1)^[k] x.2.1)).length ≤
      2 * (eClaim x).length + 1 := by
  have h1 := length_iterate_guardStep_le d x.1 x.2.1 k
  have h2 : x.1.2 ≤ (eParam x.1).length := by
    rw [length_encProd, encUnary_apply, List.length_replicate]; omega
  have h3 : 2 * (eParam x.1).length + 1 + (2 * (eState x.2.1).length + 1) ≤
      (eClaim x).length := by
    simp only [eClaim, length_encProd]; omega
  rw [length_encProd]
  dsimp only
  omega

/-- The length bounds on the parts of a claim and of its test. -/
private lemma claim_facts {d : Desc} {e : ℕ} (k₁ k₂ : ℕ) (he : 0 < e)
    (x : (List Bool × ℕ) × ((SCfg × List ℕ) × (ℕ × List Bool))) :
    (eParam x.1).length ≤ (eClaim x).length ∧
    ((encProd encUnary encUnary (e, x.1.2)).length + 1) ^ k₁ ≤
      (2 * e + 2) ^ k₁ * ((eClaim x).length + 1) ^ k₁ ∧
    (List.replicate (e * (x.1.2 + 1).size) true).length ≤ e * ((eClaim x).length + 1) ∧
    blockLen e x.1 + 1 ≤ 2 ^ e * ((eClaim x).length + 1) ^ e ∧
    (encNat (blockLen e x.1)).length ≤ e * ((eClaim x).length + 1) ∧
    (encProd eParam eState (x.1, (guardStep d x.1)^[blockLen e x.1] x.2.1)).length ≤
      2 * (eClaim x).length + 1 ∧
    ((encProd eState (encProd encUnary encBits) (blockStep d e (x.1, x.2.1), x.2.2)).length +
        1) ^ k₂ ≤ 6 ^ k₂ * ((eClaim x).length + 1) ^ k₂ := by
  set m := (eClaim x).length with hm
  have hparts : (eParam x.1).length + (eState x.2.1).length +
      (encProd encUnary encBits x.2.2).length ≤ m := by
    simp only [hm, eClaim, length_encProd]; omega
  have hR' : x.1.2 ≤ (eParam x.1).length := by
    rw [length_encProd, encUnary_apply, List.length_replicate]; omega
  have hRm : x.1.2 ≤ m := by omega
  have hpair : (encProd encUnary encUnary (e, x.1.2)).length + 1 ≤ (2 * e + 2) * (m + 1) := by
    rw [length_encProd, encUnary_apply, encUnary_apply, List.length_replicate,
      List.length_replicate]
    nlinarith
  have hword : (List.replicate (e * (x.1.2 + 1).size) true).length ≤ e * (m + 1) := by
    rw [List.length_replicate]
    exact Nat.mul_le_mul_left _ ((Nat.size_le.2 Nat.lt_two_pow_self).trans (by omega))
  refine ⟨by omega, ?_, hword, ?_, (length_encNat_ofBits_le _).trans hword,
    length_iterate_claim_le d x _, ?_⟩
  · rw [← mul_pow]; exact Nat.pow_le_pow_left hpair _
  · exact (blockLen_bounds he x.1).2.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  · have hresult : (eState (blockStep d e (x.1, x.2.1))).length ≤ 2 * m + 1 := by
      have := length_iterate_claim_le d x (blockLen e x.1)
      rw [length_encProd] at this
      dsimp only at this
      change (eState ((guardStep d x.1)^[blockLen e x.1] x.2.1)).length ≤ _
      omega
    rw [← mul_pow]
    refine Nat.pow_le_pow_left ?_ _
    rw [length_encProd]
    dsimp only
    omega

/-- **Claims about blocks.** The claims that a bit of the framed state after a block of about
`R ^ e` steps is wrong form a problem in time `(m + 1) ^ (e + K)` and space `(m + 1) ^ K`, where
`m` is the length of the claim and `K` depends neither on `e` nor on the simulated machine. -/
private theorem exists_claim_mem_TISP : ∃ K : ℕ, ∀ (d : Desc) (e : ℕ), 0 < e →
    {x : (List Bool × ℕ) × ((SCfg × List ℕ) × (ℕ × List Bool)) |
        ((delimit (eState (blockStep d e (x.1, x.2.1))) ++ [true]).drop x.2.2.1).take 1 ≠
          x.2.2.2} ∈
      TISP eClaim (fun m => (m + 1) ^ (e + K)) fun m => (m + 1) ^ K := by
  obtain ⟨k₀, hstep⟩ := exists_guardStep_inO
  have hcount : ComputableInPolyTime (fun y : ℕ × ℕ => y.1 * (y.2 + 1).size)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)) (.const 1)))
  obtain ⟨k₁, _, hcount⟩ := hcount.exists_degree
  obtain ⟨k₂, _, htest⟩ := wrongBit_polyTime.exists_degree
  refine ⟨k₀ + k₁ + k₂ + 3, fun d e he => ?_⟩
  -- the counter
  have hR := (ComputableInO.snd encBits encUnary).comp'
    (ComputableInO.fst eParam (encProd eState (encProd encUnary encBits)))
  have hword := (hcount.inO.comp'
      ((ComputableInO.const (encIn := eClaim) (encMid := encUnary) e).prod hR)).of_enc_eq
    (encC := encBits)
    (g := fun x : (List Bool × ℕ) × ((SCfg × List ℕ) × (ℕ × List Bool)) =>
      List.replicate (e * (x.1.2 + 1).size) true) fun _ => rfl
  have hn := ComputableInO.bitsToNat.comp' hword
  -- the run of the block
  have hrest := ComputableInO.snd eParam (encProd eState (encProd encUnary encBits))
  have hinit := (ComputableInO.fst eParam (encProd eState (encProd encUnary encBits))).prod
    hrest.fst'
  have hiter := iterate_guardStep_pair d
  have hsize := length_iterate_claim_le d
  have hrun := ComputableInO.iterate (encIn := eClaim) (encB := encProd eParam eState)
    (n := fun x => blockLen e x.1) (init := fun x => (x.1, x.2.1))
    (step := fun z => (z.1, guardStep d z.1 z.2))
    (R := fun x => (2 * (eClaim x).length + 2) ^ k₀)
    (Q := fun x => (2 * (eClaim x).length + 2) ^ k₀) (B := fun x => 2 * (eClaim x).length + 1)
    hn hinit (hstep d)
    (fun x k _ => by rw [hiter]; exact Nat.pow_le_pow_left (Nat.succ_le_succ (hsize x k)) _)
    (fun x k _ => by rw [hiter]; exact Nat.pow_le_pow_left (Nat.succ_le_succ (hsize x k)) _)
    (fun x k _ => by rw [hiter]; exact hsize x k)
  have hres := ((ComputableInO.snd eParam eState).comp' hrun).of_enc_eq
    (encC := eState) (g := fun x => blockStep d e (x.1, x.2.1)) fun x => by rw [hiter]; rfl
  have hfinal := htest.inO.comp' (hres.prod hrest.snd')
  have hfacts := fun x => claim_facts (d := d) k₁ k₂ he x
  have hset : {x : (List Bool × ℕ) × ((SCfg × List ℕ) × (ℕ × List Bool)) |
        ((delimit (eState (blockStep d e (x.1, x.2.1))) ++ [true]).drop x.2.2.1).take 1 ≠
          x.2.2.2} =
      {x | decide (((delimit (eState (blockStep d e (x.1, x.2.1))) ++ [true]).drop
        x.2.2.1).take 1 ≠ x.2.2.2) = true} := by
    ext x; exact decide_eq_true_iff.symm
  rw [hset, mem_TISP_iff_computableInO, indicator_eq_iff.mpr fun _ => Iff.rfl]
  refine hfinal.mono (40 + (2 * e + 2) ^ k₁ + 2 ^ e * (2 ^ k₀ + 2 + (e + 1) ^ 2) + 2 ^ k₀ +
    2 * e + 6 ^ k₂) (fun x => ?_) fun x => ?_
  · obtain ⟨hP, hcnt, hrep, hlen, hbits, hfirst, htest⟩ := hfacts x
    set m := (eClaim x).length with hm
    set K := k₀ + k₁ + k₂ + 3 with hK
    have hY : m + 1 ≤ (m + 1) ^ (e + K) := Nat.le_self_pow (by omega) _
    have hpow (a : ℕ) (ha : a ≤ e + K) : (m + 1) ^ a ≤ (m + 1) ^ (e + K) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) ha
    rw [hiter]
    exact claim_time_arith (c := 2 ^ k₀) hP hY
      (hcnt.trans (Nat.mul_le_mul_left _ (hpow _ (by omega))))
      (hrep.trans (Nat.mul_le_mul_left e hY)) (block_term_le (K := K) (by omega) hlen hbits)
      hfirst (htest.trans (Nat.mul_le_mul_left _ (hpow _ (by omega))))
  · obtain ⟨hP, hcnt, hrep, hlen, hbits, hfirst, htest⟩ := hfacts x
    set m := (eClaim x).length with hm
    set K := k₀ + k₁ + k₂ + 3 with hK
    have hY : m + 1 ≤ (m + 1) ^ K := Nat.le_self_pow (by omega) _
    have hpow (a : ℕ) (ha : a ≤ K) : (m + 1) ^ a ≤ (m + 1) ^ K :=
      Nat.pow_le_pow_right (Nat.succ_pos _) ha
    rw [hiter]
    exact claim_space_arith (b := 2 ^ e * (2 ^ k₀ + 2 + (e + 1) ^ 2)) hP hY
      (hcnt.trans (Nat.mul_le_mul_left _ (hpow _ (by omega))))
      (hrep.trans (Nat.mul_le_mul_left e hY)) (pow_double_le (by omega))
      (hbits.trans (Nat.mul_le_mul_left e hY)) hfirst
      (htest.trans (Nat.mul_le_mul_left _ (hpow _ (by omega))))

/-! ### The run of the guarded simulation on a padded instance -/

/-- The bound on the length of the encoded configurations of an honest run, for a machine
description of length `D` within space `c (n^N + 1)`. -/
private def honestBound (c D : ℕ) : ℕ := 2 * ((12 * D + 40) * (2 * c + 3)) + 2 * D + 4

/-- **Honest configurations are short.** The states of the simulation of a machine within the
space `S ≤ c (|w| ^ N + 1)`, with the oracle `wordLook`, are encoded in `O(|w| ^ N)` bits. -/
private lemma honest_length {k : ℕ} {State : Type} [Fintype State] (eSt : State ↪ ℕ)
    (M : MultiTapeTM k Bool State) {p : List Bool × ℕ} {b : Bool} {T S c N : ℕ} (hN : 0 < N)
    (hM : M.ComputesInTimeAndSpace p.1 [b] T S) (hS : S ≤ c * ((p.1.length + 1) ^ N + 1))
    (j : ℕ) :
    (eState ((lookStep (desc eSt eBit M) wordLook p)^[j] (init (desc eSt eBit M), []))).length ≤
      honestBound c (descLen (desc eSt eBit M)) * (p.1.length + 1) ^ N := by
  set d := desc eSt eBit M with hd
  set D := descLen d with hD
  have hfaith : ∀ q ≤ (p.1.map eBit).length + 1,
      wordLook (p, q) = inputSymbol (p.1.map eBit) q := fun _ _ => rfl
  rw [lookStep_iterate_eq_stepOut d wordLook hfaith]
  obtain ⟨hc, hout, -⟩ := honest_bounds eSt M hM j
  have hinv := inv_iterate d (p.1.map eBit) j
  set s := (stepOut d (p.1.map eBit))^[j] (init d, [])
  have hlist : (encList encUnary s.2).length ≤ 2 * D + 1 := by
    have h := length_encList_le encUnary s.2 (b := D) fun o ho => by
      simpa only [encUnary_apply, List.length_replicate] using hinv.2.2 o ho
    have : s.2.length * (2 * D + 1) ≤ 1 * (2 * D + 1) := Nat.mul_le_mul_right _ hout
    omega
  set n := p.1.length with hn
  set Y := (n + 1) ^ N with hY
  have hnY : n + 1 ≤ Y := Nat.le_self_pow hN.ne' _
  have hY1 : 1 ≤ Y := le_trans (by omega) hnY
  have hSY : S + (encNat n).length + 2 ≤ (2 * c + 3) * Y := by
    have h1 : (encNat n).length ≤ n := by
      rw [length_encNat_eq_size]; exact Nat.size_le.2 Nat.lt_two_pow_self
    have h3 : c * (Y + 1) ≤ c * (2 * Y) := Nat.mul_le_mul_left _ (by omega)
    nlinarith only [hS, h1, h3, hnY, hY1]
  have hcfg : (eCfg s.1).length ≤ (12 * D + 40) * ((2 * c + 3) * Y) :=
    hc.trans (Nat.mul_le_mul_left _ hSY)
  have hsplit : (eState s).length = 2 * (eCfg s.1).length + 1 + (encList encUnary s.2).length :=
    length_encProd _ _ _
  unfold honestBound
  nlinarith only [hcfg, hsplit, hlist, hY1, Nat.mul_le_mul_left D hY1]

/-- The length of the counter of the padded instance: the length `n + 1` rounded up to the power
`(n + 1) ^ N` of two, times a constant. -/
private def padLen (N CM n : ℕ) : ℕ := 2 ^ (N * (n + 1).size + CM)

/-- The padded instance: the word, and a bound on the length of the configurations. -/
private def padWord (N CM : ℕ) (w : List Bool) : List Bool × ℕ := (w, padLen N CM w.length)

private lemma padLen_bounds (N CM n : ℕ) :
    CM * (n + 1) ^ N ≤ padLen N CM n ∧ padLen N CM n ≤ 2 ^ (N + CM) * (n + 1) ^ N := by
  unfold padLen
  refine ⟨?_, ?_⟩
  · rw [pow_add, Nat.mul_comm (2 ^ _)]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (polynomialPaddingPower_bounds N _).1
  · calc 2 ^ (N * (n + 1).size + CM) = 2 ^ (N * (n + 1).size) * 2 ^ CM := pow_add _ _ _
      _ ≤ (2 ^ N * (n + 1) ^ N) * 2 ^ CM :=
          Nat.mul_le_mul_right _ (polynomialPaddingPower_bounds N _).2
      _ = 2 ^ (N + CM) * (n + 1) ^ N := by rw [pow_add]; ring

private lemma length_eParam_padWord (N CM : ℕ) (w : List Bool) :
    (eParam (padWord N CM w)).length = 2 * w.length + 1 + padLen N CM w.length := by
  simp only [padWord, length_encProd, encBits_apply, encUnary_apply, List.length_replicate]

private lemma length_eParam_padWord_le {N CM : ℕ} (hN : 0 < N) (w : List Bool) :
    (eParam (padWord N CM w)).length ≤ (2 ^ (N + CM) + 3) * (w.length + 1) ^ N := by
  have h1 : w.length + 1 ≤ (w.length + 1) ^ N := Nat.le_self_pow hN.ne' _
  have h2 := (padLen_bounds N CM w.length).2
  rw [length_eParam_padWord, Nat.add_mul]
  omega

/-- The padded instance, computed from the instance. -/
private theorem padWord_inO {α : Type} (enc : α ↪ List Bool) {N : ℕ} (hN : 0 < N) (CM : ℕ) :
    ComputableInO (fun a => padWord N CM (enc a)) enc eParam
      (fun a => (enc a).length +
        ((enc a).length + (enc a).length + ((enc a).length + 1) ^ (N + 1)))
      (fun a => (enc a).length +
        ((enc a).length + (enc a).length + ((enc a).length + 1) ^ N)) := by
  have henc : ComputableInO (fun a : α => enc a) enc encBits (fun a => (enc a).length)
      fun a => (enc a).length := ComputableInO.of_eq fun _ => rfl
  exact henc.prod
    ((computableInO_unary_roundedPower hN CM).comp' (ComputableInO.lengthNat.comp' henc))

/-- **Soundness of the guarded run.** If the guarded run outputs the bit `1`, the machine
accepts. -/
private lemma guard_output_sound {k : ℕ} {State : Type} [Fintype State] (eSt : State ↪ ℕ)
    (M : MultiTapeTM k Bool State) {p : List Bool × ℕ} {b : Bool} {T S : ℕ}
    (hM : M.ComputesInTimeAndSpace p.1 [b] T S)
    (hshort : ∀ j, (eState ((lookStep (desc eSt eBit M) wordLook p)^[j]
      (init (desc eSt eBit M), []))).length ≤ p.2) (m : ℕ)
    (h : decide ([1] = ((guardStep (desc eSt eBit M) p)^[m] (init (desc eSt eBit M), [])).2) =
      true) : b = true := by
  have hfaith : ∀ q ≤ (p.1.map eBit).length + 1,
      wordLook (p, q) = inputSymbol (p.1.map eBit) q := fun _ _ => rfl
  rw [iterate_guardStep_eq hshort, lookStep_iterate_eq_stepOut _ wordLook hfaith] at h
  have hsim := congrArg Prod.fst (simulate_desc eSt eBit M p.1 m)
  simp only [simulate] at hsim
  rw [hsim] at h
  have h' : [1] = (M.runFrom (M.initCfg p.1) m).output.map eBit := of_decide_eq_true h
  obtain ⟨b', hb, h1⟩ := List.map_eq_singleton_iff.mp h'.symm
  have hpre := hM.output_runFrom_prefix m
  rw [hb] at hpre
  have hbg : b' = b := by
    have := hpre.eq_of_length (by simp)
    simpa using this
  rw [← hbg]
  cases b'
  · exact absurd h1 (by decide)
  · rfl

/-- **Completeness of the guarded run.** If the machine accepts, the guarded run outputs the bit
`1` after the running time of the machine. -/
private lemma guard_output_complete {k : ℕ} {State : Type} [Fintype State] (eSt : State ↪ ℕ)
    (M : MultiTapeTM k Bool State) {p : List Bool × ℕ} {T S : ℕ}
    (hM : M.ComputesInTimeAndSpace p.1 [true] T S)
    (hshort : ∀ j, (eState ((lookStep (desc eSt eBit M) wordLook p)^[j]
      (init (desc eSt eBit M), []))).length ≤ p.2) {m : ℕ} (hm : T ≤ m) :
    decide ([1] = ((guardStep (desc eSt eBit M) p)^[m] (init (desc eSt eBit M), [])).2) =
      true := by
  have hfaith : ∀ q ≤ (p.1.map eBit).length + 1,
      wordLook (p, q) = inputSymbol (p.1.map eBit) q := fun _ _ => rfl
  rw [iterate_guardStep_eq hshort, lookStep_iterate_eq_stepOut _ wordLook hfaith]
  have hsim := congrArg Prod.fst (simulate_desc eSt eBit M p.1 m)
  simp only [simulate] at hsim
  rw [hsim, (hM.runFrom_of_le hm).2]
  rfl

/-! ### Arithmetic of the improvement -/

/-- A time bound for the padding. -/
private lemma pad_time_le {n N Mt Dt : ℕ} (hMN : N + 1 ≤ Mt) (hD : 3 ≤ Dt) :
    n + (n + n + (n + 1) ^ (N + 1)) ≤ Dt * (n + (n + 1) ^ Mt) + Dt := by
  have h1 : (n + 1) ^ (N + 1) ≤ (n + 1) ^ Mt := Nat.pow_le_pow_right (Nat.succ_pos _) hMN
  have h2 : 3 * (n + (n + 1) ^ Mt) ≤ Dt * (n + (n + 1) ^ Mt) := Nat.mul_le_mul_right _ hD
  omega

/-- The length of a claim about a state of the run, in the length of the instance. -/
private lemma claim_len_le {Y L R j wl B : ℕ} (hY : 1 ≤ Y) (hL : L ≤ (B + 3) * Y)
    (hR : R ≤ B * Y) (hj : j ≤ 2 * L + 2) (hw : wl ≤ 1) :
    2 * L + 1 + (2 * R + 1 + (2 * j + 1 + wl)) + 1 ≤ (8 * (B + 3) + 12) * Y := by
  nlinarith only [hY, hL, hR, hj, hw]

/-- The length of the state and its output, in the length of the parameter. -/
private lemma param_state_le {L S Aq Y W Dt : ℕ} (hS : S ≤ L) (hL : L ≤ Aq * Y) (hY : Y ≤ W)
    (hD : 3 * Aq ≤ Dt) (hDt : 1 ≤ Dt) : 2 * L + 1 + S ≤ Dt * W + Dt := by
  nlinarith only [hS, hL, Nat.mul_le_mul hD hY, hDt]

/-- The number of blocks of an honest run, and the length of their states. -/
private lemma list_len_le {m R Z Y B c W Dt : ℕ} (hmZ : m ≤ (2 * c + 1) * Z) (hR : R ≤ B * Y)
    (hBY : 1 ≤ B * Y) (hZY : Z * Y = W) (hD : (2 * c + 1) * (3 * B) ≤ Dt) :
    m * (2 * R + 1) ≤ Dt * W + Dt := by
  have h1 : 2 * R + 1 ≤ 3 * (B * Y) := by omega
  calc m * (2 * R + 1) ≤ ((2 * c + 1) * Z) * (3 * (B * Y)) := Nat.mul_le_mul hmZ h1
    _ = ((2 * c + 1) * (3 * B)) * (Z * Y) := by ring
    _ ≤ Dt * W := by rw [hZY]; exact Nat.mul_le_mul_right _ hD
    _ ≤ Dt * W + Dt := Nat.le_add_right _ _

/-- The run is cut into blocks: a block count `m` covers the time. -/
private lemma exists_block_count {T ℓ c Z : ℕ} (hℓ : 0 < ℓ) (hTZ : T ≤ ℓ * (2 * c * Z))
    (hZ : 1 ≤ Z) : ∃ m, T ≤ ℓ * m ∧ m ≤ (2 * c + 1) * Z := by
  refine ⟨T / ℓ + 1, (Nat.lt_mul_div_succ T hℓ).le, ?_⟩
  rw [Nat.add_mul (2 * c) 1, Nat.one_mul]
  exact Nat.add_le_add (Nat.div_le_of_le_mul hTZ) hZ

/-- The time of the machine is covered by the blocks. -/
private lemma time_le_blocks {X E Z ℓ c : ℕ} (hX : X = E * Z) (hE : E ≤ ℓ) (hX1 : 1 ≤ X) :
    c * (X + 1) ≤ ℓ * (2 * c * Z) :=
  calc c * (X + 1) ≤ c * (2 * X) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * c * (E * Z) := by rw [hX]; ring
    _ ≤ 2 * c * (ℓ * Z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hE)
    _ = ℓ * (2 * c * Z) := by ring

private lemma pow_blocks_mul {n N W : ℕ} (hW : 1 ≤ W) :
    (n + 1) ^ (N * (W - 1)) * (n + 1) ^ N = (n + 1) ^ (N * W) := by
  rw [← pow_add, ← Nat.mul_add_one, Nat.sub_add_cancel hW]
/-! ### Improving a simulation -/

/-- Every problem in time `(n + 1) ^ (N x)` and space `(n + 1) ^ N` is in nondeterministic time
`(n + 1) ^ (N y)`, for every `N > 0`. -/
private def Simulation (x y : ℕ) : Prop :=
  ∀ N, 0 < N → ∀ {α : Type} (enc : α ↪ List Bool),
    TISP enc (fun n => (n + 1) ^ (N * x)) (fun n => (n + 1) ^ N) ⊆
      NTIME enc fun n => (n + 1) ^ (N * y)

private theorem simulation_one_one : Simulation 1 1 := fun N _ _ _ => by
  rw [Nat.mul_one]
  exact TISP_subset_DTIME.trans DTIME_subset_NTIME

/-- **The two-quantifier simulation.** Let a machine decide `A` in time `c ((n + 1) ^ (N x') + 1)`
and space `c ((n + 1) ^ N + 1)`, where `x' = e + (N₁ y - 1)`, and let the claims about blocks of
about `R ^ e` steps be in nondeterministic time `(m + 1) ^ (N₁ y)`. Then `A` is in
`Σ₂TIME((n + 1) ^ (N N₁ y))`. -/
private theorem sigma_of_blocks {α : Type} {enc : α ↪ List Bool} {A : Set α} {k : ℕ}
    {State : Type} [Fintype State] (eSt : State ↪ ℕ) {M : MultiTapeTM k Bool State}
    {c N e N₁ y x' : ℕ} (hN0 : 0 < N) (he0 : 0 < e) (hNy : 2 ≤ N₁ * y)
    (hx'e : x' = e + (N₁ * y - 1))
    (hM : ∀ a, M.ComputesInTimeAndSpace (enc a) [indicator A a]
      (c * (((enc a).length + 1) ^ (N * x') + 1)) (c * (((enc a).length + 1) ^ N + 1)))
    (hclaims : {x : (List Bool × ℕ) × ((SCfg × List ℕ) × (ℕ × List Bool)) |
        ((delimit (eState (blockStep (desc eSt eBit M) e (x.1, x.2.1))) ++ [true]).drop
          x.2.2.1).take 1 ≠ x.2.2.2} ∈ NTIME eClaim fun m => (m + 1) ^ (N₁ * y)) :
    A ∈ SigmaTwoTIME enc fun n => (n + 1) ^ (N * (N₁ * y)) := by
  set d := desc eSt eBit M with hd
  obtain ⟨CM, hCM⟩ : ∃ CM, CM = honestBound c (descLen d) := ⟨_, rfl⟩
  have hCM0 : 0 < CM := by rw [hCM]; unfold honestBound; omega
  -- the configurations of the run are short
  have hshortR (a : α) (j : ℕ) :
      (eState ((lookStep d wordLook (padWord N CM (enc a)))^[j] (init d, []))).length ≤
        padLen N CM (enc a).length := by
    have h := honest_length eSt M (p := padWord N CM (enc a)) hN0 (hM a) le_rfl j
    rw [← hCM] at h
    exact h.trans (padLen_bounds N CM _).1
  have hRL (a : α) :
      padLen N CM (enc a).length ≤ (eParam (padWord N CM (enc a))).length := by
    rw [length_eParam_padWord]; omega
  have hiter (a : α) (i : ℕ) :
      (fun s => blockStep d e (padWord N CM (enc a), s))^[i] (init d, []) =
        (guardStep d (padWord N CM (enc a)))^[blockLen e (padWord N CM (enc a)) * i]
          (init d, []) := by
    rw [Function.iterate_mul]
    rfl
  have hshort (a : α) (i : ℕ) :
      (eState ((fun s => blockStep d e (padWord N CM (enc a), s))^[i] (init d, []))).length ≤
        padLen N CM (enc a).length := by
    rw [hiter]
    exact (length_iterate_guardStep_le _ _ _ _).trans (max_le (hshortR a 0) le_rfl)
  -- the constants
  set B := 2 ^ (N + CM) with hB
  set Q := 8 * (B + 3) + 12 with hQ
  obtain ⟨Dt, hD1, hD2, hD3, hD4, hD5⟩ : ∃ Dt, 3 ≤ Dt ∧ B + 3 ≤ Dt ∧ Q ^ (N₁ * y) ≤ Dt ∧
      3 * (B + 3) ≤ Dt ∧ (2 * c + 1) * (3 * B) ≤ Dt :=
    ⟨3 + 3 * (B + 3) + Q ^ (N₁ * y) + (2 * c + 1) * (3 * B), by omega, by omega, by omega,
      by omega, by omega⟩
  have hMN : N + 1 ≤ N * (N₁ * y) := by
    have := Nat.mul_le_mul_left N hNy
    omega
  have hNM : N ≤ N * (N₁ * y) := by omega
  refine mem_SigmaTwoTIME_of_chain_of_mem_NTIME (eP := eParam) (eS := eState)
    (τ := fun m => (m + 1) ^ (N₁ * y)) (P := fun a => padWord N CM (enc a))
    (s₀ := (init d, [])) (next := blockStep d e) (goal := fun z => decide ([1] = z.2.2))
    (padWord_inO enc hN0 CM) hclaims (computableInO_decide_one_eq_output eParam eCfg)
    (fun a i => (hshort a i).trans (hRL a)) (fun a m hm => ?_) ⟨Dt, fun a => ?_, fun a => ?_,
      fun a i j w hj hw => ?_, fun a ha => ?_⟩
  · -- soundness: a guarded state is a state of the run
    change decide ([1] = ((fun s => blockStep d e (padWord N CM (enc a), s))^[m]
      (init d, [])).2) = true at hm
    rw [hiter] at hm
    exact (indicator_eq_iff.mp rfl a).mpr (guard_output_sound eSt M (hM a) (hshortR a) _ hm)
  · exact pad_time_le hMN hD1
  · exact ((length_eParam_padWord_le hN0 (enc a)).trans
      (Nat.mul_le_mul hD2 (Nat.pow_le_pow_right (Nat.succ_pos _) hNM))).trans
      (Nat.le_add_right _ _)
  · -- the claims about a state of the run
    have hY1 : 1 ≤ ((enc a).length + 1) ^ N := Nat.pow_pos (Nat.succ_pos _)
    have hs := (hshort a i).trans (padLen_bounds N CM _).2
    have hlen : (eClaim (padWord N CM (enc a),
        ((fun s => blockStep d e (padWord N CM (enc a), s))^[i] (init d, []), (j, w)))).length +
          1 ≤ Q * ((enc a).length + 1) ^ N := by
      have hsplit : (eClaim (padWord N CM (enc a),
          ((fun s => blockStep d e (padWord N CM (enc a), s))^[i] (init d, []), (j, w)))).length =
          2 * (eParam (padWord N CM (enc a))).length + 1 +
            (2 * (eState ((fun s => blockStep d e (padWord N CM (enc a), s))^[i]
              (init d, []))).length + 1 + (2 * j + 1 + w.length)) := by
        simp only [eClaim, length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
      rw [hsplit]
      exact claim_len_le hY1 (length_eParam_padWord_le hN0 (enc a)) hs hj hw
    change ((eClaim (padWord N CM (enc a),
        ((fun s => blockStep d e (padWord N CM (enc a), s))^[i] (init d, []), (j, w)))).length +
          1) ^ (N₁ * y) ≤ Dt * ((enc a).length + 1) ^ (N * (N₁ * y)) + Dt
    refine (Nat.pow_le_pow_left hlen _).trans ?_
    rw [mul_pow, ← pow_mul]
    exact (Nat.mul_le_mul_right _ hD3).trans (Nat.le_add_right _ _)
  · -- completeness: the honest run, in blocks
    set n := (enc a).length with hn
    have hRpow : (n + 1) ^ N ≤ padLen N CM n :=
      (Nat.le_mul_of_pos_left _ hCM0).trans (padLen_bounds N CM n).1
    have hlow : (n + 1) ^ (N * e) ≤ blockLen e (padWord N CM (enc a)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hRpow e).trans (blockLen_bounds he0 (padWord N CM (enc a))).1
    have hℓ0 : 0 < blockLen e (padWord N CM (enc a)) :=
      (Nat.pow_pos (Nat.succ_pos _)).trans_le hlow
    have hX : (n + 1) ^ (N * x') = (n + 1) ^ (N * e) * (n + 1) ^ (N * (N₁ * y - 1)) := by
      rw [hx'e, Nat.mul_add, pow_add]
    have hTZ := time_le_blocks (c := c) hX hlow (Nat.pow_pos (Nat.succ_pos _))
    obtain ⟨m, hTm, hmZ⟩ := exists_block_count hℓ0 hTZ (Nat.pow_pos (Nat.succ_pos _))
    refine ⟨m, ?_, ?_, ?_⟩
    · change decide ([1] = ((fun s => blockStep d e (padWord N CM (enc a), s))^[m]
        (init d, [])).2) = true
      rw [hiter]
      exact guard_output_complete eSt M ((indicator_eq_iff.mp rfl a).mp ha ▸ hM a)
        (hshortR a) hTm
    · change (encProd eParam eState (padWord N CM (enc a),
        (fun s => blockStep d e (padWord N CM (enc a), s))^[m] (init d, []))).length ≤ _
      rw [length_encProd]
      exact param_state_le ((hshort a m).trans (hRL a)) (length_eParam_padWord_le hN0 (enc a))
        (Nat.pow_le_pow_right (Nat.succ_pos _) hNM) hD4 (by omega)
    · refine (length_encList_le eState _ (b := padLen N CM n) fun z hz => ?_).trans ?_
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
        exact hshort a (i + 1)
      · rw [List.length_map, List.length_range]
        exact list_len_le hmZ (padLen_bounds N CM n).2
          (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.succ_pos _)))
          (pow_blocks_mul (by omega)) hD5

/-- One improvement: a simulation with exponents `x` and `y`, applied to the claims about blocks,
gives one with exponents `N₁ (x + y) - K - 1` and `⌈N₁ y p / q⌉`. -/
private theorem Simulation.step {K : ℕ}
    (hK : ∀ (d : Desc) (e : ℕ), 0 < e →
      {x : (List Bool × ℕ) × ((SCfg × List ℕ) × (ℕ × List Bool)) |
          ((delimit (eState (blockStep d e (x.1, x.2.1))) ++ [true]).drop x.2.2.1).take 1 ≠
            x.2.2.2} ∈
        TISP eClaim (fun m => (m + 1) ^ (e + K)) fun m => (m + 1) ^ K)
    {t' : ℕ → ℕ} {p q C : ℕ} (hq : 0 < q) (hqp : q ≤ p) (ht' : ∀ m, t' m ^ q ≤ C * (m + 1) ^ p)
    (hN : NTIME encBits id ⊆ DTIME encBits t') {x y N₁ : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hN₁ : K + 2 ≤ N₁) (h : Simulation x y) :
    Simulation (N₁ * (x + y) - K - 1) ((N₁ * y * p + q - 1) / q) := by
  intro N hN0 α enc A hA
  set x' := N₁ * (x + y) - K - 1 with hx'
  set y' := (N₁ * y * p + q - 1) / q with hy'
  set e := N₁ * x - K with he
  have hKx : K + 2 ≤ N₁ * x := hN₁.trans (Nat.le_mul_of_pos_right _ hx)
  have hNy : 2 ≤ N₁ * y := (show 2 ≤ N₁ by omega).trans (Nat.le_mul_of_pos_right _ hy)
  have he0 : 0 < e := by omega
  have heK : e + K = N₁ * x := by omega
  have hx'e : x' = e + (N₁ * y - 1) := by
    have : N₁ * (x + y) = N₁ * x + N₁ * y := Nat.mul_add _ _ _
    omega
  have hy'q : N₁ * y * p ≤ y' * q := by
    have h1 := Nat.div_add_mod (N₁ * y * p + q - 1) q
    have h2 := Nat.mod_lt (N₁ * y * p + q - 1) hq
    rw [← hy', Nat.mul_comm] at h1
    omega
  have hyy' : N₁ * y ≤ y' := by
    refine (Nat.le_div_iff_mul_le hq).2 ?_
    have := Nat.mul_le_mul_left (N₁ * y) hqp
    omega
  -- the machine for `A`
  obtain ⟨c, ⟨k, State, hfin, M, hM⟩, -⟩ := mem_TISP_iff_computableInO.mp hA
  have : Fintype State := Fintype.ofFinite State
  let eSt : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  have hM' (a : α) : M.ComputesInTimeAndSpace (enc a) [indicator A a]
      (c * (((enc a).length + 1) ^ (N * x') + 1)) (c * (((enc a).length + 1) ^ N + 1)) := by
    simpa only [encBool_apply] using hM a
  -- the claims about blocks, in nondeterministic time
  have hclaims := h N₁ (by omega) eClaim
    (TISP_mono (fun m => (congrArg ((m + 1) ^ ·) heK).le)
      (fun m => Nat.pow_le_pow_right (Nat.succ_pos m) (show K ≤ N₁ by omega))
      (hK (desc eSt eBit M) e he0))
  have hSig := sigma_of_blocks eSt hN0 he0 hNy hx'e hM' hclaims
  exact SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow hN ht' hq
    (show 1 ≤ N * (N₁ * y) from le_trans (by omega) (Nat.mul_le_mul_left N hNy))
    (Nat.mul_le_mul_left N hyy')
    (by nlinarith only [Nat.mul_le_mul_left N hy'q]) hSig

/-- The improvements of a simulation reach a ratio below `q / p`. -/
private theorem exists_ratio_step {p q x y K N₁ y' : ℕ} (hq : 0 < q) (hqp : q ≤ p)
    (hgap : p ^ 2 < p * q + q ^ 2) (hx : 0 < x) (hr : x * q ≤ y * p)
    (hN₁ : 2 * p * (p + q) * (K + 1) + K + 2 ≤ N₁) (hy' : q * y' ≤ N₁ * y * p + q) {n : ℕ}
    (h : 2 * p * (p + q) * y + n * x ≤ 2 * p * (p + q) * x) :
    2 * p * (p + q) * y' + (n + 1) * (N₁ * (x + y) - K - 1) ≤
      2 * p * (p + q) * (N₁ * (x + y) - K - 1) := by
  have hp : 0 < p := hq.trans_le hqp
  set G := 2 * p * (p + q) with hG
  have hG0 : 0 < G := Nat.mul_pos (Nat.mul_pos Nat.two_pos hp) (by omega)
  have hGK : G * (K + 1) ≤ N₁ := le_trans (by omega) hN₁
  have hGN : G ≤ N₁ := (Nat.le_mul_of_pos_right _ (Nat.succ_pos K)).trans hGK
  have hKN : K + 1 ≤ N₁ * (x + y) := by
    have : N₁ ≤ N₁ * (x + y) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  set x' := N₁ * (x + y) - K - 1 with hx'
  have hx'Z : (x' : ℤ) = N₁ * (x + y) - K - 1 := by
    have : x' + K + 1 = N₁ * (x + y) := by omega
    have := congrArg (fun m : ℕ => (m : ℤ)) this
    push_cast at this
    omega
  -- the gain of one step
  have hW : ((x : ℤ) + y) ≤ (p + q) * (q * (x + y) - p * x) := by
    have e : (p : ℤ) * ((p + q) * (q * (x + y) - p * x) - (x + y)) =
        (p * q + q ^ 2 - 1) * (y * p - x * q) + x * (p + q) * (p * q + q ^ 2 - p ^ 2 - 1) := by
      ring
    have h1 : (0 : ℤ) ≤ p * q + q ^ 2 - 1 := by
      have : 0 < q ^ 2 := by positivity
      have : (0 : ℤ) < q ^ 2 := by exact_mod_cast this
      nlinarith
    have h2 : (0 : ℤ) ≤ y * p - x * q := by
      have : (x : ℤ) * q ≤ y * p := by exact_mod_cast hr
      omega
    have h3 : (0 : ℤ) ≤ p * q + q ^ 2 - p ^ 2 - 1 := by
      have : (p : ℤ) ^ 2 + 1 ≤ p * q + q ^ 2 := by exact_mod_cast hgap
      omega
    have h0 : (0 : ℤ) ≤ p * ((p + q) * (q * (x + y) - p * x) - (x + y)) := by
      rw [e]
      exact add_nonneg (mul_nonneg h1 h2) (mul_nonneg (by positivity) h3)
    have := (mul_nonneg_iff_of_pos_left (show (0 : ℤ) < p by exact_mod_cast hp)).mp h0
    omega
  have hgain : (x : ℤ) * x' ≤ G * (y * x' - y' * x) := by
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq
    refine le_of_mul_le_mul_left ?_ hq'
    have h1 : (G : ℤ) * (N₁ * y * (q * (x + y) - p * x) - q * (y * (K + 1) + x)) ≤
        G * (q * y * x' - q * y' * x) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : (q : ℤ) * y' ≤ N₁ * y * p + q := by exact_mod_cast hy'
      have := mul_le_mul_of_nonneg_right this (show (0 : ℤ) ≤ x by positivity)
      rw [hx'Z]
      linarith
    have h2 : 2 * (N₁ : ℤ) * (x + y) * (x * q) ≤ G * (N₁ * y * (q * (x + y) - p * x)) := by
      have h3 : (x : ℤ) * q ≤ y * p := by exact_mod_cast hr
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℤ) ≤ 2 * N₁ * (x + y) by positivity)
      have h5 := mul_le_mul_of_nonneg_left hW (show (0 : ℤ) ≤ 2 * N₁ * (y * p) by positivity)
      have e : (G : ℤ) * (N₁ * y * (q * (x + y) - p * x)) =
          2 * N₁ * (y * p) * ((p + q) * (q * (x + y) - p * x)) := by
        rw [hG]; push_cast; ring
      rw [e]
      linarith
    have h6 : (G : ℤ) * (y * (K + 1) + x) ≤ N₁ * x * (x + y) := by
      have a1 : (G : ℤ) * (K + 1) ≤ N₁ * x := by
        have : G * (K + 1) ≤ N₁ * x := hGK.trans (Nat.le_mul_of_pos_right _ hx)
        exact_mod_cast this
      have a2 : (G : ℤ) ≤ N₁ * x := by
        have : G ≤ N₁ * x := hGN.trans (Nat.le_mul_of_pos_right _ hx)
        exact_mod_cast this
      have b1 := mul_le_mul_of_nonneg_right a1 (show (0 : ℤ) ≤ y by positivity)
      have b2 := mul_le_mul_of_nonneg_right a2 (show (0 : ℤ) ≤ x by positivity)
      linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (show (0 : ℤ) ≤ q by positivity)
    have h8 : (x' : ℤ) ≤ N₁ * (x + y) := by rw [hx'Z]; omega
    have h9 := mul_le_mul_of_nonneg_left h8 (show (0 : ℤ) ≤ q * x by positivity)
    linarith
  have hfinal : (x : ℤ) * (G * y' + (n + 1) * x') ≤ x * (G * x') := by
    have h1 : (G : ℤ) * y + n * x ≤ G * x := by exact_mod_cast h
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ x' by positivity)
    linarith
  have := le_of_mul_le_mul_left hfinal (show (0 : ℤ) < x by exact_mod_cast hx)
  exact_mod_cast this

/-- **Simulations up to the golden ratio.** Let `p / q ≥ 1` be below the golden ratio, that is
`p ^ 2 < p q + q ^ 2`. There are exponents `x` and `y` with `y / x < q / p`, depending only on `p`
and `q`, such that if nondeterministic linear time is in deterministic time `t'` with
`t' m = O(m ^ (p / q))`, then every problem decided in time `(n + 1) ^ (N x)` and space
`(n + 1) ^ N`, for `N > 0`, is in nondeterministic time `(n + 1) ^ (N y)`. This is Fortnow and
van Melkebeek's induction ([van Melkebeek, Lemma 4.1][VanMelkebeek2007]) for multitape machines,
with a deterministic hypothesis. -/
theorem exists_TISP_succ_pow_subset_NTIME_succ_pow {p q : ℕ} (hq : 0 < q) (hqp : q ≤ p)
    (hgap : p ^ 2 < p * q + q ^ 2) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ y * p < x * q ∧
      ∀ {t' : ℕ → ℕ} {C : ℕ}, (∀ m, t' m ^ q ≤ C * (m + 1) ^ p) →
      NTIME encBits id ⊆ DTIME encBits t' → ∀ N, 0 < N → ∀ {α : Type} (enc : α ↪ List Bool),
        TISP enc (fun n => (n + 1) ^ (N * x)) (fun n => (n + 1) ^ N) ⊆
          NTIME enc fun n => (n + 1) ^ (N * y) := by
  obtain ⟨K, hK⟩ := exists_claim_mem_TISP
  have hp : 0 < p := hq.trans_le hqp
  set G := 2 * p * (p + q) with hG
  have hG0 : 0 < G := Nat.mul_pos (Nat.mul_pos Nat.two_pos hp) (by omega)
  set N₁ := G * (K + 1) + K + 2 with hN₁
  have key (n : ℕ) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      (∀ {t' : ℕ → ℕ} {C : ℕ}, (∀ m, t' m ^ q ≤ C * (m + 1) ^ p) →
        NTIME encBits id ⊆ DTIME encBits t' → Simulation x y) ∧
      (y * p < x * q ∨ G * y + n * x ≤ G * x) := by
    induction n with
    | zero => exact ⟨1, 1, one_pos, one_pos, fun _ _ => simulation_one_one, Or.inr (by omega)⟩
    | succ n ih =>
      obtain ⟨x, y, hx, hy, hsim, h | h⟩ := ih
      · exact ⟨x, y, hx, hy, hsim, Or.inl h⟩
      by_cases hlt : y * p < x * q
      · exact ⟨x, y, hx, hy, hsim, Or.inl hlt⟩
      have hNy : 2 ≤ N₁ * y := (show 2 ≤ N₁ by omega).trans (Nat.le_mul_of_pos_right _ hy)
      have hNx : K + 2 ≤ N₁ * x := (show K + 2 ≤ N₁ by omega).trans (Nat.le_mul_of_pos_right _ hx)
      have hx' : 0 < N₁ * (x + y) - K - 1 := by
        have : N₁ * (x + y) = N₁ * x + N₁ * y := Nat.mul_add _ _ _
        omega
      have h1 := Nat.div_add_mod (N₁ * y * p + q - 1) q
      have h2 := Nat.mod_lt (N₁ * y * p + q - 1) hq
      have h3 : N₁ * y ≤ N₁ * y * p := Nat.le_mul_of_pos_right _ hp
      have hy' : 0 < (N₁ * y * p + q - 1) / q := Nat.div_pos (by omega) hq
      refine ⟨_, _, hx', hy', fun ht' hN => Simulation.step hK hq hqp ht' hN hx hy
        (by omega) (hsim ht' hN), Or.inr ?_⟩
      exact exists_ratio_step hq hqp hgap hx (Nat.le_of_not_lt hlt) (by rw [hN₁, hG])
        (by omega) h
  obtain ⟨x, y, hx, hy, hsim, h | h⟩ := key G
  · exact ⟨x, y, hx, hy, h, fun ht' hN => hsim ht' hN⟩
  · have := Nat.mul_pos hG0 hy
    omega

end Cslib.Complexity
