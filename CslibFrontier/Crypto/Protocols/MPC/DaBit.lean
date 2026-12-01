/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Languages.Probabilistic.Sharing
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Doubly-Authenticated Bits (daBits) and Extended daBits (edaBits)

This module formalizes doubly-authenticated bits (daBits, Rotaru and Wood 2019) and extended
daBits (edaBits, Escudero, Ghosh, Keller, Rachuri, and Scholl, CRYPTO 2020) for converting between
Boolean (`ZMod 2` / `Bool`) and arithmetic (`ZMod q`) secret sharings:

1. **daBit Correlation (`DaBit`, `sampleDaBit`):** consistent additive sharings
   `([b]_q, [b]_2)` of a uniform secret bit `b : Bool`, support characterization
   (`mem_support_sampleDaBit_iff`), and exact proper-coalition marginal uniformity
   (`eval_restrict_sampleDaBit`).
2. **Exact Boolean-to-Arithmetic (`B2A`) Conversion (`b2aLocalShare`, `b2aAuthShare`):**
   masking an input bit `[x]_2` by `[b]_2`, opening `c = x ⊕ b`, and computing
   `[x]_q = if c then 1 - [b]_q else [b]_q = c + [b]_q - 2 * c * [b]_q`, including lifting to
   SPDZ `AuthShare` ([DamgardPastroSmartZakarias2012]) preserving `Valid alpha`.
3. **`MPC.Basic` `b2aProtocol`:** `m`-party protocol in the `daBitWorld` hybrid model realizing
   `b2aFunctionality` with additive output correctness (`sum_output_b2aProtocol`) and exact
   proper-coalition perfect semi-honest privacy (`perfectSemiHonestPrivateProper_b2aProtocol`).
4. **Extended daBits (`EdaBit`, `sampleEdaBit`, `bitsToZMod`, `a2bMasked`):** consistent pairs
   `([r]_q, ([r_0]_2, …, [r_{k-1}]_2))` with `r = ∑ j, r_j * 2^j`, exact proper-coalition privacy
   (`eval_restrict_sampleEdaBit`), exact masked-decomposition and wrap-around carry identities
   (`a2bMasked_sub_noWrap`, `a2bMasked_sub_wrap_int`, `a2bMasked_add_wrap_int`,
   `a2bMasked_add_zmod_pow_two`), exact ring uniformity over `ZMod (2 ^ k)`
   (`eval_map_add_bitsToZMod_pow_two`), and statistical flooding privacy over `ZMod q` with
   `s`-bit slack (`dist_add_bitsToZMod_le`, `dist_add_bitsToZMod_lt_inv_pow`).

## References

* Dragos Rotaru and Tim Wood, "Marbled Circuits: Mixing Arithmetic and Boolean Circuits with
  Active Security", INDOCRYPT 2019.
* Daniel Escudero, Satrajit Ghosh, Marcel Keller, Rahul Rachuri, and Peter Scholl, "Improved
  Primitives for MPC over Mixed Arithmetic-Binary Circuits", CRYPTO 2020.
* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp
open Cslib.BitString
open Cslib.Crypto.Protocols.MPC.SPDZ
open scoped Cslib.Probability.PMF

/-! ### 1. Doubly-Authenticated Bits (`DaBit`) -/

/-- A doubly-authenticated bit correlation among `m` parties over arithmetic modulus `q`:
additive shares of the same secret bit `b` in `ZMod q` and `ZMod 2`. -/
@[ext] structure DaBit (q m : ℕ) where
  /-- Party `i`'s additive share of `b` in `ZMod q`. -/
  arithShares : Fin m → ZMod q
  /-- Party `i`'s additive share of `b` in `ZMod 2`. -/
  boolShares : Fin m → ZMod 2
  deriving DecidableEq, Inhabited

namespace DaBit

/-- Reconstructed arithmetic secret `∑ i, d.arithShares i : ZMod q`. -/
def arithSecret {q m : ℕ} (d : DaBit q m) : ZMod q :=
  ∑ i : Fin m, d.arithShares i

/-- Reconstructed Boolean secret `∑ i, d.boolShares i : ZMod 2`. -/
def boolSecret {q m : ℕ} (d : DaBit q m) : ZMod 2 :=
  ∑ i : Fin m, d.boolShares i

/-- Reconstructed Boolean value of `d` as a `Bool`. -/
def bit {q m : ℕ} (d : DaBit q m) : Bool :=
  bitEquiv d.boolSecret

/-- Consistency invariant: there exists a bit `b : Bool` shared identically in `ZMod q` and
`ZMod 2`. -/
def Consistent {q m : ℕ} (d : DaBit q m) : Prop :=
  ∃ b : Bool, d.arithSecret = (b.toNat : ZMod q) ∧ d.boolSecret = bitEquiv.symm b

theorem consistent_iff {q m : ℕ} (d : DaBit q m) :
    d.Consistent ↔ d.arithSecret = ((d.bit).toNat : ZMod q) := by
  constructor
  · rintro ⟨b, ha, hb⟩
    have hbit : d.bit = b := by
      simp [bit, hb]
    rw [hbit, ha]
  · intro ha
    refine ⟨d.bit, ha, ?_⟩
    exact (bitEquiv.symm_apply_apply d.boolSecret).symm

end DaBit

/-- Ideal correlated `daBit` sampler: draws `b ← uniform Bool`, then independent uniform additive
`m`-party shares of `(b.toNat : ZMod q)` and `bitEquiv.symm b : ZMod 2`. -/
noncomputable def sampleDaBit (q m : ℕ) [NeZero q] : ProbComp (DaBit q m) := do
  let b ← ProbComp.uniform Bool
  let arith ← ProbComp.sampleAdditiveShares m (b.toNat : ZMod q)
  let bool ← ProbComp.sampleAdditiveShares m (bitEquiv.symm b)
  return ⟨arith, bool⟩

/-- Exact support characterization of `sampleDaBit`: `d` is supported iff `d.Consistent`. -/
theorem mem_support_sampleDaBit_iff {q m : ℕ} [NeZero m] [NeZero q] (d : DaBit q m) :
    d ∈ (ProbComp.eval (sampleDaBit q m)).support ↔ d.Consistent := by
  simp only [sampleDaBit, DaBit.Consistent, DaBit.arithSecret, DaBit.boolSecret,
    pmf_norm, ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  constructor
  · rintro ⟨b, _, a, ha, u, hu, rfl⟩
    refine ⟨b, ?_, ?_⟩
    · exact ProbComp.sum_sampleAdditiveShares _ ha
    · exact ProbComp.sum_sampleAdditiveShares _ hu
  · rintro ⟨b, ha, hu⟩
    refine ⟨b, Cslib.Probability.PMF.mem_support_uniformOfFintype b, d.arithShares, ?_,
      d.boolShares, ?_, ?_⟩
    · exact (ProbComp.mem_support_sampleAdditiveShares_iff _ _).mpr ha
    · exact (ProbComp.mem_support_sampleAdditiveShares_iff _ _).mpr hu
    · rfl

/-- For any proper coalition `I ≠ Finset.univ`, the corrupted parties' `daBit` shares
`(I.restrict d.arithShares, I.restrict d.boolShares)` are uniformly distributed on
`(I → ZMod q) × (I → ZMod 2)`, independent of the underlying bit. -/
theorem eval_restrict_sampleDaBit {q m : ℕ} [NeZero m] [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) :
    (ProbComp.eval (sampleDaBit q m)).map (fun d => (I.restrict d.arithShares,
        I.restrict d.boolShares)) =
      PMF.uniformOfFintype (((i : I) → ZMod q) × ((i : I) → ZMod 2)) := by
  simp only [sampleDaBit, pmf_norm, ProbComp.eval_uniform]
  have hcond : ∀ b : Bool,
      ((ProbComp.eval (ProbComp.sampleAdditiveShares m (b.toNat : ZMod q))).bind fun arith =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitEquiv.symm b))).map fun bool =>
          (I.restrict arith, I.restrict bool)) =
      PMF.uniformOfFintype (((i : I) → ZMod q) × ((i : I) → ZMod 2)) := by
    intro b
    have hinner : ∀ aI : (i : I) → ZMod q,
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitEquiv.symm b))).map
            (fun bool => (aI, I.restrict bool)) =
          (PMF.uniformOfFintype ((i : I) → ZMod 2)).map (fun bI => (aI, bI)) := by
      intro aI
      rw [← ProbComp.eval_restrict_sampleAdditiveShares I hI (bitEquiv.symm b), PMF.map_comp]
      rfl
    have hstep1 :
        ((ProbComp.eval (ProbComp.sampleAdditiveShares m (b.toNat : ZMod q))).bind fun arith =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitEquiv.symm b))).map fun bool =>
            (I.restrict arith, I.restrict bool)) =
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (b.toNat : ZMod q))).bind fun arith =>
          (PMF.uniformOfFintype ((i : I) → ZMod 2)).map fun bI => (I.restrict arith, bI) :=
      congrArg (PMF.bind _) (funext fun arith => hinner (I.restrict arith))
    rw [hstep1]
    have hpull :
        ((ProbComp.eval (ProbComp.sampleAdditiveShares m (b.toNat : ZMod q))).bind fun arith =>
          (PMF.uniformOfFintype ((i : I) → ZMod 2)).map fun bI => (I.restrict arith, bI)) =
        ((ProbComp.eval (ProbComp.sampleAdditiveShares m (b.toNat : ZMod q))).map I.restrict).bind
          fun aI => (PMF.uniformOfFintype ((i : I) → ZMod 2)).map fun bI => (aI, bI) := by
      rw [PMF.bind_map]
      rfl
    rw [hpull, ProbComp.eval_restrict_sampleAdditiveShares I hI (b.toNat : ZMod q),
      Cslib.Probability.PMF.uniformOfFintype_bind_map]
    rw [show (fun p : ((i : I) → ZMod q) × ((i : I) → ZMod 2) => (p.fst, p.snd)) = id from
      funext fun ⟨_, _⟩ => rfl, PMF.map_id]
  have hbind :
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (b.toNat : ZMod q))).bind fun arith =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitEquiv.symm b))).map fun bool =>
            (I.restrict arith, I.restrict bool)) =
      (PMF.uniformOfFintype Bool).bind fun _ =>
        PMF.uniformOfFintype (((i : I) → ZMod q) × ((i : I) → ZMod 2)) :=
    congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext hcond)
  change ((PMF.uniformOfFintype Bool).bind fun b => _) = _ at hbind
  rw [show ((PMF.uniformOfFintype Bool).bind fun b =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares m (b.toNat : ZMod q))).bind fun arith =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitEquiv.symm b))).bind fun bool =>
          PMF.pure (I.restrict arith, I.restrict bool)) =
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (b.toNat : ZMod q))).bind fun arith =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitEquiv.symm b))).map fun bool =>
            (I.restrict arith, I.restrict bool)) from rfl]
  rw [hbind, PMF.bind_const]

/-! ### 2. Boolean-to-Arithmetic (`B2A`) Conversion and SPDZ `AuthShare` Lifting -/

/-- Local `B2A` arithmetic conversion share for party `i`: given opened masked bit `c = x ⊕ b`
and party `i`'s arithmetic `daBit` share `b_i` of `b`, output party `i`'s share of `x`:
`if c then (if i.val = 0 then 1 else 0) - b_i else b_i`. -/
def b2aLocalShare {q m : ℕ} (c : Bool) (i : Fin m) (b_i : ZMod q) : ZMod q :=
  if c then (if i.val = 0 then 1 else 0) - b_i else b_i

/-- `b2aLocalShare c i` is an involution for every `c : Bool` and `i : Fin m`. -/
theorem b2aLocalShare_involutive {q m : ℕ} (c : Bool) (i : Fin m) (u : ZMod q) :
    b2aLocalShare c i (b2aLocalShare c i u) = u := by
  cases c <;> simp [b2aLocalShare]

/-- Algebraic identity for `B2A`: `if c then 1 - b else b = c + b - 2 * c * b` in `ZMod q`. -/
theorem b2aFormula_eq_poly {q : ℕ} (c : Bool) (b : ZMod q) :
    (if c then 1 - b else b) = (c.toNat : ZMod q) + b - 2 * (c.toNat : ZMod q) * b := by
  cases c
  · simp [Bool.toNat]
  · simp [Bool.toNat]; ring

/-- Exact additive reconstruction of `B2A` from a consistent `daBit`:
if `∑ i, b_i = (b.toNat : ZMod q)` and `c = (bitEquiv (∑ i, x_i)) ^^ b`, then
`∑ i, b2aLocalShare c i b_i = ((bitEquiv (∑ i, x_i)).toNat : ZMod q)`. -/
theorem sum_b2aLocalShare_eq {q m : ℕ} [NeZero m]
    (xShares : Fin m → ZMod 2) (bShares : Fin m → ZMod q) (b : Bool)
    (hb : ∑ i : Fin m, bShares i = (b.toNat : ZMod q)) :
    let x := bitEquiv (∑ i : Fin m, xShares i)
    ∑ i : Fin m, b2aLocalShare (xor x b) i (bShares i) = (x.toNat : ZMod q) := by
  intro x
  cases hx : x <;> cases hb' : b
  · simp [b2aLocalShare, hb, hb']
  · simp [b2aLocalShare, Finset.sum_sub_distrib, hb, hb']
  · simp [b2aLocalShare, Finset.sum_sub_distrib, hb, hb']
  · simp [b2aLocalShare, hb, hb']

/-- SPDZ authenticated `B2A` conversion: given opened masked bit `c = x ⊕ b` and authenticated
arithmetic `daBit` share `⟨b⟩`, return `AuthShare.addConst 1 (-sb)` if `c` else `sb`
([DamgardPastroSmartZakarias2012]). -/
def b2aAuthShare {q m : ℕ} (c : Bool) (sb : AuthShare q m) : AuthShare q m :=
  if c then AuthShare.addConst 1 (-sb) else sb

/-- `b2aAuthShare` preserves the SPDZ global MAC invariant `Valid alpha`. -/
theorem Valid.b2aAuthShare {q m : ℕ} [NeZero m] {alpha : ZMod q} (c : Bool) {sb : AuthShare q m}
    (hsb : sb.Valid alpha) : (b2aAuthShare c sb).Valid alpha := by
  cases c
  · exact hsb
  · exact AuthShare.Valid.addConst 1 (AuthShare.Valid.neg hsb)

/-- Each party's value share in `b2aAuthShare c sb` agrees pointwise with `b2aLocalShare c`. -/
theorem valShares_b2aAuthShare_eq {q m : ℕ} (c : Bool) (sb : AuthShare q m) (i : Fin m) :
    (b2aAuthShare c sb).valShares i = b2aLocalShare c i (sb.valShares i) := by
  cases c
  · rfl
  · by_cases hi : i.val = 0
    · simp only [b2aAuthShare, b2aLocalShare, AuthShare.addConst, hi, ↓reduceIte]
      change -sb.valShares i + 1 = 1 - sb.valShares i
      ring
    · simp only [b2aAuthShare, b2aLocalShare, AuthShare.addConst, hi, ↓reduceIte]
      change -sb.valShares i = 0 - sb.valShares i
      ring

/-- Exact secret recovery for `b2aAuthShare`: when `c = x ^^ b` and `sb.secret = (b.toNat : ZMod q)`
with `[NeZero m]`, `(b2aAuthShare c sb).secret = (x.toNat : ZMod q)`. -/
theorem secret_b2aAuthShare_eq {q m : ℕ} [NeZero m] (x b : Bool) {sb : AuthShare q m}
    (hsb : sb.secret = (b.toNat : ZMod q)) :
    (b2aAuthShare (xor x b) sb).secret = (x.toNat : ZMod q) := by
  change (∑ i : Fin m, (b2aAuthShare (xor x b) sb).valShares i) = _
  simp_rw [valShares_b2aAuthShare_eq]
  have hsum : ∑ i : Fin m, sb.valShares i = (b.toNat : ZMod q) := hsb
  cases x <;> cases b
  · simp [b2aLocalShare, hsum]
  · simp [b2aLocalShare, Finset.sum_sub_distrib, hsum]
  · simp [b2aLocalShare, Finset.sum_sub_distrib, hsum]
  · simp [b2aLocalShare, hsum]

/-! ### 3. `MPC.Basic` `B2A` Conversion Protocol in the `daBit` Hybrid World -/

/-- Hybrid oracle specification providing `m`-party `daBit` shares `(b_i^A, b_i^B)`. -/
@[reducible] def daBitSpec (q m : ℕ) : MultiOracleSpec where
  Op := Unit
  arity _ := m
  Query _ _ := Unit
  Answer _ _ := ZMod q × ZMod 2

/-- Ideal memoryless world answering `.oracle ()` queries via `sampleDaBit q m`. -/
noncomputable def daBitWorld (q m : ℕ) [NeZero q] : MultiOracleWorld (daBitSpec q m) :=
  fun () _ => (fun d => fun i => (d.arithShares i, d.boolShares i)) <$> sampleDaBit q m

/-- Schedule for `b2aProtocol q m`: one `daBit` oracle round followed by one all-to-all broadcast
round in `ZMod 2`. -/
@[reducible] def b2aSchedule (q m : ℕ) : Schedule m (daBitSpec q m) :=
  .oracle () (Function.Embedding.refl (Fin m)) ::
    allToAllSchedule m (spec := daBitSpec q m) (ZMod 2)

/-- `m`-party `B2A` conversion protocol in `daBitWorld q m`:
1. Query `daBitSpec` for shares `(b_i^A, b_i^B)` of a random bit `b`.
2. Broadcast `c_i = x_i + b_i^B : ZMod 2`.
3. Reconstruct `c = bitEquiv (∑ j, c_j)` and output `b2aLocalShare c i b_i^A : ZMod q`. -/
def b2aProtocol (q m : ℕ) :
    Protocol m (daBitSpec q m) (b2aSchedule q m)
      (fun _ => ZMod 2) (fun _ => Unit) (fun _ => ZMod q) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := m) (spec := daBitSpec q m)
      (State := fun _ => ZMod 2 × Unit)
      (Out := fun _ => ZMod q)
      (op := ()) (parties := Function.Embedding.refl (Fin m))
      (sc := allToAllSchedule m (spec := daBitSpec q m) (ZMod 2))
      (fun _ _ => ())
      (broadcastSteps m (spec := daBitSpec q m)
        (Msg := ZMod 2)
        (State := fun i => (ZMod 2 × Unit) ×
          (Round.oracle (spec := daBitSpec q m) ()
            (Function.Embedding.refl (Fin m))).Received i)
        (Out := fun _ => ZMod q)
        (fun i ((x_i, _), recv) => x_i + (recv i rfl).snd)
        (fun i (_, recv) msgs =>
          b2aLocalShare (bitEquiv (∑ j : Fin m, msgs j)) i (recv i rfl).fst))

/-- Party `i`'s `daBit` oracle received record determined by `(bA_i, bB_i)`. -/
def receivedDaBit {q m : ℕ} (i : Fin m) (pair : ZMod q × ZMod 2) :
    (Round.oracle (spec := daBitSpec q m) ()
      (Function.Embedding.refl (Fin m))).Received i :=
  fun _ _ => pair

private theorem deliverOracle_daBit_eq {q m : ℕ}
    (sh : Fin m → ZMod q × ZMod 2) (i : Fin m) :
    Round.deliverOracle (spec := daBitSpec q m) (op := ())
      (Function.Embedding.refl (Fin m)) sh i = receivedDaBit i (sh i) :=
  Round.received_oracle_ext fun _ hs => congrArg sh hs

/-- Complete `PartyView` in `b2aProtocol` from input `x_i`, `daBit` share `pair_i`, and broadcast
shares `msgs`. -/
def b2aViewOf {q m : ℕ} (i : Fin m) (x_i : ZMod 2) (pair_i : ZMod q × ZMod 2)
    (msgs : Fin m → ZMod 2) :
    PartyView (fun _ => ZMod 2) (fun _ => Unit) (b2aSchedule q m) i where
  input := x_i
  coins := ()
  received := (receivedDaBit i pair_i,
    receivedScheduleOfInbox (spec := daBitSpec q m) i msgs (allPairs m))

private theorem evalWith_b2aProtocol {q m : ℕ} [NeZero q] (x : Fin m → ZMod 2) :
    (b2aProtocol q m).evalWith (daBitWorld q m) x =
      (ProbComp.eval (sampleDaBit q m)).map fun d =>
        let msgs : Fin m → ZMod 2 := fun j => x j + d.boolShares j
        let c : Bool := bitEquiv (∑ j : Fin m, msgs j)
        (fun i => b2aViewOf i (x i) (d.arithShares i, d.boolShares i) msgs,
         fun i => b2aLocalShare c i (d.arithShares i)) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin m => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [b2aProtocol, daBitWorld, Steps.evalWith_oracle, evalWith_broadcastSteps,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.pure_map]
  change ((ProbComp.eval (sampleDaBit q m)).map _) = _
  refine congrArg (PMF.map · (ProbComp.eval (sampleDaBit q m))) (funext fun d => ?_)
  have hm : Round.deliverOracle (spec := daBitSpec q m) (op := ())
      (Function.Embedding.refl (Fin m)) (fun j => (d.arithShares j, d.boolShares j)) =
      fun i => receivedDaBit i (d.arithShares i, d.boolShares i) :=
    funext (deliverOracle_daBit_eq fun j => (d.arithShares j, d.boolShares j))
  rw [hm]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rfl
  · simp only [Protocol.outputOfView, Steps.outputAt, outputAt_broadcastSteps]
    rfl

/-- Output correctness of `b2aProtocol`: every supported execution outputs additive `ZMod q`
shares summing to `((bitEquiv (∑ i, x i)).toNat : ZMod q)`. -/
theorem sum_output_b2aProtocol {q m : ℕ} [NeZero m] [NeZero q] (x : Fin m → ZMod 2)
    {res : ((i : Fin m) → PartyView (fun _ => ZMod 2) (fun _ => Unit) (b2aSchedule q m) i) ×
      ((i : Fin m) → ZMod q)}
    (hres : res ∈ ((b2aProtocol q m).evalWith (daBitWorld q m) x).support) :
    (∑ i : Fin m, res.snd i) = ((bitEquiv (∑ i : Fin m, x i)).toNat : ZMod q) := by
  rw [evalWith_b2aProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨d, hd, rfl⟩ := hres
  have hdCons := (mem_support_sampleDaBit_iff d).mp hd
  obtain ⟨b, ha, hb⟩ := hdCons
  have hc : bitEquiv (∑ j : Fin m, (x j + d.boolShares j)) =
      xor (bitEquiv (∑ j : Fin m, x j)) b := by
    rw [Finset.sum_add_distrib, map_add, show ∑ j : Fin m, d.boolShares j = d.boolSecret from rfl,
      hb, RingEquiv.apply_symm_apply]
    rfl
  dsimp only
  rw [hc]
  exact sum_b2aLocalShare_eq x d.arithShares b ha

/-- Ideal randomized `B2A` functionality: outputs uniform additive `ZMod q` shares of
`((bitEquiv (∑ i, x i)).toNat : ZMod q)`. -/
noncomputable def b2aFunctionality (q m : ℕ) [NeZero q] :
    Functionality m (fun _ => ZMod 2) (fun _ => ZMod q) :=
  fun x => ProbComp.sampleAdditiveShares m ((bitEquiv (∑ i : Fin m, x i)).toNat : ZMod q)

/-- Proper-coalition simulator for `b2aProtocol` in `daBitWorld q m`:
samples a uniform public masked bit `c : Bool` and uniform broadcast shares `cE` on
`Finset.univ.erase j₀` (for an honest party `j₀ ∉ I`) summing to `bitEquiv.symm c`, recovers each
corrupted party `i ∈ I`'s Boolean share as `msgs i.val + xI i` and its arithmetic `daBit` share via
the involution `b2aLocalShare c i.val (outI i)`. -/
noncomputable def b2aSim (q m : ℕ) [NeZero q] (I : Finset (Fin m)) :
    CoalitionSimulator (b2aSchedule q m) (fun _ => ZMod 2) (fun _ => Unit) (fun _ => ZMod q) I :=
  fun xI outI => do
    let c ← ProbComp.uniform Bool
    if hIc : (Iᶜ : Finset (Fin m)).Nonempty then
      let j₀ : Fin m := hIc.choose
      let cE ← ProbComp.uniform ((k : (Finset.univ.erase j₀ : Finset (Fin m))) → ZMod 2)
      let msgs : Fin m → ZMod 2 := ProbComp.completeSharesErase j₀ (bitEquiv.symm c) cE
      return fun i =>
        b2aViewOf i.val (xI i) (b2aLocalShare c i.val (outI i), msgs i.val + xI i) msgs
    else
      return fun i =>
        b2aViewOf i.val (xI i) (b2aLocalShare c i.val (outI i), xI i) (fun _ => 0)

/-- **Perfect Semi-Honest Privacy for `b2aProtocol`:** `b2aProtocol` perfectly simulates every
proper static coalition `I ≠ Finset.univ` against `b2aFunctionality` in `daBitWorld q m`. -/
theorem perfectSemiHonestPrivateProper_b2aProtocol (q m : ℕ) [NeZero m] [NeZero q] :
    PerfectSemiHonestPrivateProper (b2aProtocol q m) (daBitWorld q m) (b2aFunctionality q m)
      (b2aSim q m) := by
  classical
  intro I hI x
  obtain ⟨j₀, hj₀⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hI)
  have hIc : (Iᶜ : Finset (Fin m)).Nonempty := ⟨j₀, Finset.mem_compl.mpr hj₀⟩
  let jSim : Fin m := hIc.choose
  let E : Finset (Fin m) := Finset.univ.erase jSim
  let XBool : Bool := bitEquiv (∑ j : Fin m, x j)
  let equiv : (Bool × (E → ZMod q) × (E → ZMod 2)) ≃
      ((E → ZMod q) × Bool × (E → ZMod 2)) :=
    { toFun := fun ⟨b, aE, uE⟩ =>
        let c := xor XBool b
        (fun k => b2aLocalShare c k.val (aE k), c, fun k => x k.val + uE k)
      invFun := fun ⟨zE, c, cE⟩ =>
        let b := xor XBool c
        (b, fun k => b2aLocalShare c k.val (zE k), fun k => x k.val + cE k)
      left_inv := fun ⟨b, aE, uE⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · dsimp only; cases XBool <;> cases b <;> rfl
        · ext k
          dsimp only
          exact b2aLocalShare_involutive _ k.val (aE k)
        · ext k
          dsimp only
          have hx2 : x k.val + x k.val = 0 := CharTwo.add_self_eq_zero (x k.val)
          rw [← add_assoc, hx2, zero_add]
      right_inv := fun ⟨zE, c, cE⟩ => by
        have hc : xor XBool (xor XBool c) = c := by cases XBool <;> cases c <;> rfl
        refine Prod.ext ?_ (Prod.ext hc ?_)
        · ext k
          dsimp only
          rw [hc]
          exact b2aLocalShare_involutive c k.val (zE k)
        · ext k
          dsimp only
          have hx2 : x k.val + x k.val = 0 := CharTwo.add_self_eq_zero (x k.val)
          rw [← add_assoc, hx2, zero_add] }
  have hreal :
      (b2aProtocol q m).realJoint (daBitWorld q m) I x =
        (PMF.uniformOfFintype (Bool × (E → ZMod q) × (E → ZMod 2))).map fun ⟨b, aE, uE⟩ =>
          let a := ProbComp.completeSharesErase jSim (b.toNat : ZMod q) aE
          let u := ProbComp.completeSharesErase jSim (bitEquiv.symm b) uE
          let msgs : Fin m → ZMod 2 := fun j => x j + u j
          let c : Bool := bitEquiv (∑ j : Fin m, msgs j)
          (fun i : I => b2aViewOf i.val (x i.val) (a i.val, u i.val) msgs,
           fun i : Fin m => b2aLocalShare c i (a i)) := by
    simp only [Protocol.realJoint, evalWith_b2aProtocol, sampleDaBit, pmf_norm,
      ProbComp.eval_uniform]
    have hstep1 :
        ∀ (b : Bool) (aE : E → ZMod q),
          (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitEquiv.symm b))).map
            (fun u =>
              let a := ProbComp.completeSharesErase jSim (b.toNat : ZMod q) aE
              let msgs : Fin m → ZMod 2 := fun j => x j + u j
              let c : Bool := bitEquiv (∑ j : Fin m, msgs j)
              (fun i : I => b2aViewOf i.val (x i.val) (a i.val, u i.val) msgs,
               fun i : Fin m => b2aLocalShare c i (a i))) =
          (PMF.uniformOfFintype (E → ZMod 2)).map fun uE =>
            let a := ProbComp.completeSharesErase jSim (b.toNat : ZMod q) aE
            let u := ProbComp.completeSharesErase jSim (bitEquiv.symm b) uE
            let msgs : Fin m → ZMod 2 := fun j => x j + u j
            let c : Bool := bitEquiv (∑ j : Fin m, msgs j)
            (fun i : I => b2aViewOf i.val (x i.val) (a i.val, u i.val) msgs,
             fun i : Fin m => b2aLocalShare c i (a i)) := by
      intro b aE
      rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase jSim (bitEquiv.symm b),
        PMF.map_comp]
      rfl
    have hstep0 :
        ∀ b : Bool,
          ((ProbComp.eval (ProbComp.sampleAdditiveShares m (b.toNat : ZMod q))).bind fun a =>
            (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitEquiv.symm b))).map fun u =>
              let msgs : Fin m → ZMod 2 := fun j => x j + u j
              let c : Bool := bitEquiv (∑ j : Fin m, msgs j)
              (fun i : I => b2aViewOf i.val (x i.val) (a i.val, u i.val) msgs,
               fun i : Fin m => b2aLocalShare c i (a i))) =
          (PMF.uniformOfFintype (E → ZMod q)).bind fun aE =>
            (PMF.uniformOfFintype (E → ZMod 2)).map fun uE =>
              let a := ProbComp.completeSharesErase jSim (b.toNat : ZMod q) aE
              let u := ProbComp.completeSharesErase jSim (bitEquiv.symm b) uE
              let msgs : Fin m → ZMod 2 := fun j => x j + u j
              let c : Bool := bitEquiv (∑ j : Fin m, msgs j)
              (fun i : I => b2aViewOf i.val (x i.val) (a i.val, u i.val) msgs,
               fun i : Fin m => b2aLocalShare c i (a i)) := by
      intro b
      rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase jSim (b.toNat : ZMod q),
        PMF.bind_map]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (E → ZMod q))) (funext fun aE => ?_)
      exact hstep1 b aE
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext hstep0)) ?_
    have hinner : ∀ b : Bool,
        ((PMF.uniformOfFintype (E → ZMod q)).bind fun aE =>
          (PMF.uniformOfFintype (E → ZMod 2)).map fun uE =>
            let a := ProbComp.completeSharesErase jSim (b.toNat : ZMod q) aE
            let u := ProbComp.completeSharesErase jSim (bitEquiv.symm b) uE
            let msgs : Fin m → ZMod 2 := fun j => x j + u j
            let c : Bool := bitEquiv (∑ j : Fin m, msgs j)
            (fun i : I => b2aViewOf i.val (x i.val) (a i.val, u i.val) msgs,
             fun i : Fin m => b2aLocalShare c i (a i))) =
        (PMF.uniformOfFintype ((E → ZMod q) × (E → ZMod 2))).map fun ⟨aE, uE⟩ =>
          let a := ProbComp.completeSharesErase jSim (b.toNat : ZMod q) aE
          let u := ProbComp.completeSharesErase jSim (bitEquiv.symm b) uE
          let msgs : Fin m → ZMod 2 := fun j => x j + u j
          let c : Bool := bitEquiv (∑ j : Fin m, msgs j)
          (fun i : I => b2aViewOf i.val (x i.val) (a i.val, u i.val) msgs,
           fun i : Fin m => b2aLocalShare c i (a i)) := by
      intro b
      exact Cslib.Probability.PMF.uniformOfFintype_bind_map _
    simp_rw [hinner]
    rw [Cslib.Probability.PMF.uniformOfFintype_bind_map]
  have hsim : b2aSim q m I = fun xI outI => do
      let c ← ProbComp.uniform Bool
      let cE ← ProbComp.uniform ((k : E) → ZMod 2)
      let msgs : Fin m → ZMod 2 := ProbComp.completeSharesErase jSim (bitEquiv.symm c) cE
      return fun i =>
        b2aViewOf i.val (xI i) (b2aLocalShare c i.val (outI i), msgs i.val + xI i) msgs := by
    funext xI outI
    simp only [b2aSim]
    split_ifs
    rfl
  have hideal :
      ProbComp.eval (idealJoint (b2aFunctionality q m) I (b2aSim q m I) x) =
        (PMF.uniformOfFintype ((E → ZMod q) × Bool × (E → ZMod 2))).map fun ⟨zE, c, cE⟩ =>
          let z := ProbComp.completeSharesErase jSim (XBool.toNat : ZMod q) zE
          let msgs := ProbComp.completeSharesErase jSim (bitEquiv.symm c) cE
          (fun i : I => b2aViewOf i.val (x i.val)
              (b2aLocalShare c i.val (z i.val), msgs i.val + x i.val) msgs, z) := by
    rw [idealJoint, b2aFunctionality, hsim]
    simp only [Finset.restrict, pmf_norm, ProbComp.eval_uniform]
    rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase jSim (XBool.toNat : ZMod q),
      PMF.bind_map]
    change (PMF.uniformOfFintype (E → ZMod q)).bind (fun zE =>
      (PMF.uniformOfFintype Bool).bind fun c =>
        (PMF.uniformOfFintype (E → ZMod 2)).map fun cE =>
          let z := ProbComp.completeSharesErase jSim (XBool.toNat : ZMod q) zE
          let msgs := ProbComp.completeSharesErase jSim (bitEquiv.symm c) cE
          (fun i : I => b2aViewOf i.val (x i.val)
              (b2aLocalShare c i.val (z i.val), msgs i.val + x i.val) msgs, z)) = _
    have hinner : ∀ zE : E → ZMod q,
        ((PMF.uniformOfFintype Bool).bind fun c =>
          (PMF.uniformOfFintype (E → ZMod 2)).map fun cE =>
            let z := ProbComp.completeSharesErase jSim (XBool.toNat : ZMod q) zE
            let msgs := ProbComp.completeSharesErase jSim (bitEquiv.symm c) cE
            (fun i : I => b2aViewOf i.val (x i.val)
                (b2aLocalShare c i.val (z i.val), msgs i.val + x i.val) msgs, z)) =
          (PMF.uniformOfFintype (Bool × (E → ZMod 2))).map fun cc =>
            let c := cc.fst
            let cE := cc.snd
            let z := ProbComp.completeSharesErase jSim (XBool.toNat : ZMod q) zE
            let msgs := ProbComp.completeSharesErase jSim (bitEquiv.symm c) cE
            (fun i : I => b2aViewOf i.val (x i.val)
                (b2aLocalShare c i.val (z i.val), msgs i.val + x i.val) msgs, z) := by
      intro zE
      exact Cslib.Probability.PMF.uniformOfFintype_bind_map _
    simp_rw [hinner]
    rw [Cslib.Probability.PMF.uniformOfFintype_bind_map]
  rw [hideal, hreal, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv equiv, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ⟨b, aE, uE⟩ => ?_)
  have heq : equiv (b, aE, uE) =
      (fun k => b2aLocalShare (xor XBool b) k.val (aE k), xor XBool b, fun k => x k.val + uE k) :=
    rfl
  dsimp only [Function.comp_def]
  rw [heq]
  dsimp only
  have hcEq :
      bitEquiv (∑ j : Fin m, (x j + ProbComp.completeSharesErase jSim (bitEquiv.symm b) uE j)) =
        xor XBool b := by
    rw [Finset.sum_add_distrib, ProbComp.sum_completeSharesErase, map_add,
      RingEquiv.apply_symm_apply]
    rfl
  have hmsgs :
      ProbComp.completeSharesErase jSim (bitEquiv.symm (xor XBool b)) (fun k => x k.val + uE k) =
        fun j => x j + ProbComp.completeSharesErase jSim (bitEquiv.symm b) uE j := by
    ext j
    by_cases hj : j = jSim
    · subst hj
      simp only [ProbComp.completeSharesErase, ↓reduceDIte]
      have hsub : ∑ k : E, x k.val = (∑ j : Fin m, x j) - x jSim := by
        rw [Finset.sum_coe_sort E x]
        exact eq_sub_of_add_eq (Finset.sum_erase_add _ x (Finset.mem_univ jSim))
      have hsym : bitEquiv.symm (xor XBool b) = (∑ j : Fin m, x j) + bitEquiv.symm b := by
        have hX : bitEquiv.symm XBool = ∑ j : Fin m, x j :=
          bitEquiv.symm_apply_apply _
        rw [← hX, ← map_add]
        congr 1
      rw [hsym, Finset.sum_add_distrib, hsub]
      ring
    · simp [ProbComp.completeSharesErase, hj]
  have hz :
      ProbComp.completeSharesErase jSim (XBool.toNat : ZMod q)
          (fun k => b2aLocalShare (xor XBool b) k.val (aE k)) =
        fun i => b2aLocalShare (xor XBool b) i
          (ProbComp.completeSharesErase jSim (b.toNat : ZMod q) aE i) := by
    ext i
    have hsumZ :
        ∑ j : Fin m, b2aLocalShare (xor XBool b) j
            (ProbComp.completeSharesErase jSim (b.toNat : ZMod q) aE j) =
          (XBool.toNat : ZMod q) :=
      sum_b2aLocalShare_eq x (ProbComp.completeSharesErase jSim (b.toNat : ZMod q) aE) b
        (ProbComp.sum_completeSharesErase jSim (b.toNat : ZMod q) aE)
    by_cases hi : i = jSim
    · subst hi
      simp only [ProbComp.completeSharesErase, ↓reduceDIte]
      have hcongr :
          ∑ k : E, b2aLocalShare (xor XBool b) k.val (aE k) =
            ∑ k ∈ E, b2aLocalShare (xor XBool b) k
              (ProbComp.completeSharesErase jSim (b.toNat : ZMod q) aE k) := by
        rw [← Finset.sum_coe_sort E]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hkne : k.val ≠ jSim := (Finset.mem_erase.mp k.property).left
        simp [ProbComp.completeSharesErase, hkne]
      let g : Fin m → ZMod q := fun j =>
        b2aLocalShare (xor XBool b) j (ProbComp.completeSharesErase jSim (b.toNat : ZMod q) aE j)
      have hsplit : g jSim + ∑ k ∈ E, g k = ∑ j : Fin m, g j :=
        Finset.add_sum_erase Finset.univ g (Finset.mem_univ jSim)
      have hjVal :
          g jSim = b2aLocalShare (xor XBool b) jSim ((b.toNat : ZMod q) - ∑ k, aE k) := by
        simp only [g, ProbComp.completeSharesErase, ↓reduceDIte]
        rfl
      rw [hcongr, ← hsumZ, ← hjVal]
      exact (eq_sub_of_add_eq hsplit).symm
    · simp [ProbComp.completeSharesErase, hi]
  rw [hcEq, hmsgs, hz]
  refine Prod.ext (funext fun i => ?_) rfl
  refine congrArg (fun p => b2aViewOf i.val (x i.val) p _) ?_
  refine Prod.ext ?_ ?_
  · dsimp only
    exact b2aLocalShare_involutive _ i.val _
  · dsimp only
    have hx2 : x i.val + x i.val = 0 := CharTwo.add_self_eq_zero (x i.val)
    rw [add_right_comm, hx2, zero_add]

/-! ### 4. Extended daBits (`EdaBit`) and Arithmetic-to-Boolean (`A2B`) Masked Decomposition -/

/-- Interpret a `k`-bit word `r : BitString k` (LSB first, via `BitString.equivFin`) in `ZMod q`.
-/
def bitsToZMod (q : ℕ) {k : ℕ} (r : BitString k) : ZMod q :=
  ((equivFin k r : ℕ) : ZMod q)

/-- `bitsToZMod q r` equals the weighted binary digit sum `∑ j, (r j).toNat * 2 ^ j` in `ZMod q`.
-/
theorem bitsToZMod_eq_sum (q : ℕ) {k : ℕ} (r : BitString k) :
    bitsToZMod q r = ∑ j : Fin k, ((r j).toNat : ZMod q) * (2 : ZMod q) ^ (j : ℕ) := by
  simp only [bitsToZMod, val_equivFin_eq_sum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- An extended daBit (`edaBit`) of bit-length `k` among `m` parties over arithmetic modulus `q`:
additive shares of `r ∈ [0, 2 ^ k)` in `ZMod q` together with additive `ZMod 2`-shares of each
bit `r_j` (`j : Fin k`). -/
@[ext] structure EdaBit (q k m : ℕ) where
  /-- Party `i`'s additive share of `r = ∑ j, r_j * 2^j` in `ZMod q`. -/
  arithShares : Fin m → ZMod q
  /-- Party `i`'s additive `ZMod 2`-share of the `j`-th bit `r_j`. -/
  bitShares : Fin k → Fin m → ZMod 2
  deriving DecidableEq, Inhabited

namespace EdaBit

/-- Reconstructed arithmetic secret `∑ i, e.arithShares i : ZMod q`. -/
def arithSecret {q k m : ℕ} (e : EdaBit q k m) : ZMod q :=
  ∑ i : Fin m, e.arithShares i

/-- Reconstructed `k`-bit string of `e`. -/
def bits {q k m : ℕ} (e : EdaBit q k m) : BitString k :=
  fun j => bitEquiv (∑ i : Fin m, e.bitShares j i)

/-- Consistency invariant: `e.arithSecret = ∑ j, (e.bits j).toNat * 2^j` in `ZMod q`. -/
def Consistent {q k m : ℕ} (e : EdaBit q k m) : Prop :=
  e.arithSecret = bitsToZMod q e.bits

theorem consistent_iff_sum {q k m : ℕ} (e : EdaBit q k m) :
    e.Consistent ↔
      e.arithSecret = ∑ j : Fin k, ((e.bits j).toNat : ZMod q) * (2 : ZMod q) ^ (j : ℕ) := by
  rw [Consistent, bitsToZMod_eq_sum]

end EdaBit

/-- Ideal correlated `edaBit` sampler: draws uniform `r : BitString k`, then independent uniform
additive `m`-party shares of `bitsToZMod q r` in `ZMod q` and of each `r j` in `ZMod 2`. -/
noncomputable def sampleEdaBit (q k m : ℕ) [NeZero q] : ProbComp (EdaBit q k m) := do
  let r ← ProbComp.uniform (BitString k)
  let arith ← ProbComp.sampleAdditiveShares m (bitsToZMod q r)
  let bits ← OracleComp.pi (fun j : Fin k =>
    ProbComp.sampleAdditiveShares m (bitEquiv.symm (r j)))
  return ⟨arith, bits⟩

/-- Every `e` in the support of `sampleEdaBit q k m` satisfies `e.Consistent`. -/
theorem consistent_of_mem_support_sampleEdaBit {q k m : ℕ} [NeZero m] [NeZero q]
    {e : EdaBit q k m} (he : e ∈ (ProbComp.eval (sampleEdaBit q k m)).support) :
    e.Consistent := by
  simp only [sampleEdaBit, pmf_norm, ProbComp.eval_uniform, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at he
  obtain ⟨r, _, arith, harith, bitSh, hbitSh, rfl⟩ := he
  rw [EdaBit.Consistent, EdaBit.arithSecret, ProbComp.sum_sampleAdditiveShares _ harith]
  congr 1
  ext j
  have hj := (ProbComp.mem_support_pi_iff _ _).mp hbitSh j
  simp only [EdaBit.bits]
  rw [ProbComp.sum_sampleAdditiveShares _ hj, RingEquiv.apply_symm_apply]

/-- For every proper coalition `I ≠ Finset.univ`, the corrupted parties' `edaBit` shares
`(I.restrict e.arithShares, fun j => I.restrict (e.bitShares j))` are uniformly distributed and
statistically independent of the shared value `r`. -/
theorem eval_restrict_sampleEdaBit {q k m : ℕ} [NeZero m] [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) :
    (ProbComp.eval (sampleEdaBit q k m)).map (fun e =>
        (I.restrict e.arithShares, fun j => I.restrict (e.bitShares j))) =
      PMF.uniformOfFintype (((i : I) → ZMod q) × (Fin k → (i : I) → ZMod 2)) := by
  simp only [sampleEdaBit, pmf_norm, ProbComp.eval_uniform]
  have hcond : ∀ r : BitString k,
      ((ProbComp.eval (ProbComp.sampleAdditiveShares m (bitsToZMod q r))).bind fun arith =>
        (ProbComp.eval (OracleComp.pi (fun j : Fin k =>
          ProbComp.sampleAdditiveShares m (bitEquiv.symm (r j))))).map fun bitSh =>
            (I.restrict arith, fun j => I.restrict (bitSh j))) =
      PMF.uniformOfFintype (((i : I) → ZMod q) × (Fin k → (i : I) → ZMod 2)) := by
    intro r
    have hpi :
        (ProbComp.eval (OracleComp.pi (fun j : Fin k =>
          ProbComp.sampleAdditiveShares m (bitEquiv.symm (r j))))).map
          (fun bitSh j => I.restrict (bitSh j)) =
        PMF.uniformOfFintype (Fin k → (i : I) → ZMod 2) := by
      rw [← ProbComp.eval_pi_map]
      have hcongr :
          ProbComp.eval (OracleComp.pi (fun j : Fin k =>
            I.restrict <$> ProbComp.sampleAdditiveShares m (bitEquiv.symm (r j)))) =
          ProbComp.eval (OracleComp.pi (fun _ : Fin k =>
            ProbComp.uniform ((i : I) → ZMod 2))) := by
        refine ProbComp.eval_pi_congr fun j => ?_
        rw [ProbComp.eval_map, ProbComp.eval_restrict_sampleAdditiveShares I hI,
          ProbComp.eval_uniform]
      rw [hcongr, ProbComp.eval_pi]
      simp only [ProbComp.eval_uniform]
      exact Cslib.Probability.PMF.pi_uniformOfFintype
    have hinner : ∀ aI : (i : I) → ZMod q,
        (ProbComp.eval (OracleComp.pi (fun j : Fin k =>
          ProbComp.sampleAdditiveShares m (bitEquiv.symm (r j))))).map
          (fun bitSh => (aI, fun j => I.restrict (bitSh j))) =
        (PMF.uniformOfFintype (Fin k → (i : I) → ZMod 2)).map (fun bI => (aI, bI)) := by
      intro aI
      rw [← hpi, PMF.map_comp]
      rfl
    have hstep1 :
        ((ProbComp.eval (ProbComp.sampleAdditiveShares m (bitsToZMod q r))).bind fun arith =>
          (ProbComp.eval (OracleComp.pi (fun j : Fin k =>
            ProbComp.sampleAdditiveShares m (bitEquiv.symm (r j))))).map fun bitSh =>
              (I.restrict arith, fun j => I.restrict (bitSh j))) =
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitsToZMod q r))).bind fun arith =>
          (PMF.uniformOfFintype (Fin k → (i : I) → ZMod 2)).map fun bI =>
            (I.restrict arith, bI) :=
      congrArg (PMF.bind _) (funext fun arith => hinner (I.restrict arith))
    rw [hstep1]
    have hpull :
        ((ProbComp.eval (ProbComp.sampleAdditiveShares m (bitsToZMod q r))).bind fun arith =>
          (PMF.uniformOfFintype (Fin k → (i : I) → ZMod 2)).map fun bI =>
            (I.restrict arith, bI)) =
        ((ProbComp.eval (ProbComp.sampleAdditiveShares m (bitsToZMod q r))).map I.restrict).bind
          fun aI => (PMF.uniformOfFintype (Fin k → (i : I) → ZMod 2)).map fun bI => (aI, bI) := by
      rw [PMF.bind_map]
      rfl
    rw [hpull, ProbComp.eval_restrict_sampleAdditiveShares I hI (bitsToZMod q r),
      Cslib.Probability.PMF.uniformOfFintype_bind_map]
    rw [show (fun p : ((i : I) → ZMod q) × (Fin k → (i : I) → ZMod 2) => (p.fst, p.snd)) = id from
      funext fun ⟨_, _⟩ => rfl, PMF.map_id]
  have hbind :
      ((PMF.uniformOfFintype (BitString k)).bind fun r =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitsToZMod q r))).bind fun arith =>
          (ProbComp.eval (OracleComp.pi (fun j : Fin k =>
            ProbComp.sampleAdditiveShares m (bitEquiv.symm (r j))))).map fun bitSh =>
              (I.restrict arith, fun j => I.restrict (bitSh j))) =
      (PMF.uniformOfFintype (BitString k)).bind fun _ =>
        PMF.uniformOfFintype (((i : I) → ZMod q) × (Fin k → (i : I) → ZMod 2)) :=
    congrArg (PMF.bind (PMF.uniformOfFintype (BitString k))) (funext hcond)
  change ((PMF.uniformOfFintype (BitString k)).bind fun r => _) = _ at hbind
  rw [show ((PMF.uniformOfFintype (BitString k)).bind fun r =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitsToZMod q r))).bind fun arith =>
        (ProbComp.eval (OracleComp.pi (fun j : Fin k =>
          ProbComp.sampleAdditiveShares m (bitEquiv.symm (r j))))).bind fun bitSh =>
            PMF.pure (I.restrict arith, fun j => I.restrict (bitSh j))) =
      ((PMF.uniformOfFintype (BitString k)).bind fun r =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitsToZMod q r))).bind fun arith =>
          (ProbComp.eval (OracleComp.pi (fun j : Fin k =>
            ProbComp.sampleAdditiveShares m (bitEquiv.symm (r j))))).map fun bitSh =>
              (I.restrict arith, fun j => I.restrict (bitSh j))) from rfl]
  rw [hbind, PMF.bind_const]

/-- Masked `A2B` bit-string reconstruction from public `c : ZMod q` and `edaBit` bits
`r : BitString k`, computing `(c - r) mod 2^k` as a `BitString k` (when `c = x + r` without wrap
modulo `q`). -/
def a2bMasked {q k : ℕ} (c : ZMod q) (r : BitString k) : BitString k :=
  (equivFin k).symm ⟨(c.val + (2 ^ k - (equivFin k r : ℕ))) % 2 ^ k,
    Nat.mod_lt _ (pow_pos (by decide) k)⟩

/-- Exact `ZMod (2 ^ k)` recovery for `a2bMasked`: if `c = (x : ZMod q) + bitsToZMod q r`
without modular wrap (`x + equivFin k r < q`, e.g. `x, r < 2 ^ (k - 1)` and `2 ^ k ≤ q`), then
`a2bMasked c r` represents `x` modulo `2 ^ k`. -/
theorem a2bMasked_add_zmod_pow_two {q k : ℕ} {x : ℕ} (r : BitString k)
    (hxq : x + (equivFin k r : ℕ) < q) :
    ((equivFin k (a2bMasked ((x : ZMod q) + bitsToZMod q r) r) : ℕ) : ZMod (2 ^ k)) =
      (x : ZMod (2 ^ k)) := by
  have hlt : (equivFin k r : ℕ) < 2 ^ k := (equivFin k r).isLt
  have hval : (((x : ZMod q) + bitsToZMod q r : ZMod q).val) = x + (equivFin k r : ℕ) := by
    rw [bitsToZMod, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hxq]
  simp only [a2bMasked, Equiv.apply_symm_apply, Fin.val_mk, hval]
  rw [Nat.add_assoc, Nat.add_sub_of_le hlt.le, Nat.add_mod_right, ZMod.natCast_mod]

/-- Exact natural-number `A2B` subtraction identity without wrap (`r ≤ x < q`):
if `c = (x : ZMod q) - bitsToZMod q r`, then `c.val + equivFin k r = x`. -/
theorem a2bMasked_sub_noWrap {q k : ℕ} {x : ℕ} (r : BitString k)
    (hrx : (equivFin k r : ℕ) ≤ x) (hxq : x < q) :
    ((x : ZMod q) - bitsToZMod q r).val + (equivFin k r : ℕ) = x := by
  have hsub : (x : ZMod q) - bitsToZMod q r = ((x - (equivFin k r : ℕ) : ℕ) : ZMod q) := by
    rw [bitsToZMod, Nat.cast_sub hrx]
  rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hxq)]
  exact Nat.sub_add_cancel hrx

/-- Exact integer `A2B` subtraction identity with wrap-around carry bit (`x, r < q`):
if `c = (x : ZMod q) - bitsToZMod q r`, then
`(c.val : ℤ) + (equivFin k r : ℤ) - (if x < equivFin k r then (q : ℤ) else 0) = (x : ℤ)`. -/
theorem a2bMasked_sub_wrap_int {q k : ℕ} {x : ℕ} (r : BitString k)
    (hxq : x < q) (hrq : (equivFin k r : ℕ) < q) :
    (((x : ZMod q) - bitsToZMod q r).val : ℤ) + (equivFin k r : ℕ) -
      (if x < (equivFin k r : ℕ) then (q : ℤ) else 0) = x := by
  by_cases hxr : x < (equivFin k r : ℕ)
  · have hpos : x + q - (equivFin k r : ℕ) < q := by omega
    have hsub : (x : ZMod q) - bitsToZMod q r = ((x + q - (equivFin k r : ℕ) : ℕ) : ZMod q) := by
      have hle : (equivFin k r : ℕ) ≤ x + q := by omega
      rw [bitsToZMod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt hpos]
    simp only [hxr, ↓reduceIte]
    omega
  · have hrx : (equivFin k r : ℕ) ≤ x := not_lt.mp hxr
    simp only [hxr, ↓reduceIte, sub_zero]
    exact_mod_cast a2bMasked_sub_noWrap r hrx hxq

/-- Exact integer `A2B` addition identity with wrap-around carry bit (`x, r < q`):
if `c = (x : ZMod q) + bitsToZMod q r`, then `c.val < equivFin k r` detects wrap modulo `q` and
`(c.val : ℤ) + (if c.val < equivFin k r then (q : ℤ) else 0) - equivFin k r = x`. -/
theorem a2bMasked_add_wrap_int {q k : ℕ} {x : ℕ} (r : BitString k)
    (hxq : x < q) (hrq : (equivFin k r : ℕ) < q) :
    let c : ZMod q := (x : ZMod q) + bitsToZMod q r
    (c.val : ℤ) + (if c.val < (equivFin k r : ℕ) then (q : ℤ) else 0) -
      (equivFin k r : ℕ) = x := by
  intro c
  have hc : c = ((x + (equivFin k r : ℕ) : ℕ) : ZMod q) := by
    simp [c, bitsToZMod]
  by_cases hwrap : x + (equivFin k r : ℕ) < q
  · have hval : c.val = x + (equivFin k r : ℕ) := by
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hwrap]
    have hnot : ¬ c.val < (equivFin k r : ℕ) := by omega
    simp only [hnot, ↓reduceIte]
    omega
  · have hqle : q ≤ x + (equivFin k r : ℕ) := not_lt.mp hwrap
    have hsublt : x + (equivFin k r : ℕ) - q < q := by omega
    have hc' : c = ((x + (equivFin k r : ℕ) - q : ℕ) : ZMod q) := by
      rw [hc, Nat.cast_sub hqle, ZMod.natCast_self, sub_zero]
    have hval : c.val = x + (equivFin k r : ℕ) - q := by
      rw [hc', ZMod.val_natCast, Nat.mod_eq_of_lt hsublt]
    have hlt : c.val < (equivFin k r : ℕ) := by omega
    simp only [hlt, ↓reduceIte]
    omega

private def bitsToZModPowTwoEquiv (k : ℕ) (x : ZMod (2 ^ k)) : BitString k ≃ ZMod (2 ^ k) where
  toFun r := x + bitsToZMod (2 ^ k) r
  invFun y := (equivFin k).symm ⟨(y - x).val, ZMod.val_lt (y - x)⟩
  left_inv r := by
    have hlt : (equivFin k r : ℕ) < 2 ^ k := (equivFin k r).isLt
    have hsub : (x + bitsToZMod (2 ^ k) r - x).val = (equivFin k r : ℕ) := by
      rw [add_sub_cancel_left, bitsToZMod, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    apply (equivFin k).injective
    ext
    simp only [Equiv.apply_symm_apply, Fin.val_mk]
    exact hsub
  right_inv y := by
    simp only [bitsToZMod, Equiv.apply_symm_apply, Fin.val_mk, ZMod.natCast_val, ZMod.cast_id',
      id_eq, add_sub_cancel]

/-- **Exact Ring Privacy of `c = x + r` over `ZMod (2 ^ k)`:** for any fixed `x : ZMod (2 ^ k)`,
masking `x` with a uniform `k`-bit `edaBit` produces the exact uniform distribution on
`ZMod (2 ^ k)`. -/
theorem eval_map_add_bitsToZMod_pow_two (k : ℕ) (x : ZMod (2 ^ k)) :
    (PMF.uniformOfFintype (BitString k)).map (fun r => x + bitsToZMod (2 ^ k) r) =
      PMF.uniformOfFintype (ZMod (2 ^ k)) :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv (bitsToZModPowTwoEquiv k x)

private theorem bitsToZMod_injOn {q n : ℕ} (hq : 2 ^ n ≤ q) :
    Function.Injective (bitsToZMod q : BitString n → ZMod q) := by
  intro r₁ r₂ h
  have hlt1 : (equivFin n r₁ : ℕ) < q := lt_of_lt_of_le (equivFin n r₁).isLt hq
  have hlt2 : (equivFin n r₂ : ℕ) < q := lt_of_lt_of_le (equivFin n r₂).isLt hq
  have hval := congrArg ZMod.val h
  simp only [bitsToZMod, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
  exact (equivFin n).injective (Fin.ext hval)

private theorem apply_map_add_bitsToZMod {q n : ℕ} [NeZero q] (x : ℕ) (hq : x + 2 ^ n ≤ q)
    (z : ZMod q) :
    ((PMF.uniformOfFintype (BitString n)).map (fun r => (x : ZMod q) + bitsToZMod q r) z).toReal =
      if x ≤ z.val ∧ z.val < x + 2 ^ n then ((2 ^ n : ℕ) : ℝ)⁻¹ else 0 := by
  classical
  have h2n : 2 ^ n ≤ q := le_trans (Nat.le_add_left _ _) hq
  have hinj : Function.Injective (fun r : BitString n => (x : ZMod q) + bitsToZMod q r) := by
    intro r₁ r₂ h
    exact bitsToZMod_injOn h2n (add_left_cancel h)
  rw [PMF.map_apply]
  split_ifs with hz
  · have hltz : z.val - x < 2 ^ n := by omega
    let r₀ : BitString n := (equivFin n).symm ⟨z.val - x, hltz⟩
    have hr₀ : (x : ZMod q) + bitsToZMod q r₀ = z := by
      have hsum : x + (equivFin n r₀ : ℕ) = z.val := by
        simp [r₀, Nat.add_sub_cancel' hz.left]
      rw [bitsToZMod, ← Nat.cast_add, hsum, ZMod.natCast_zmod_val]
    rw [tsum_eq_single r₀]
    · simp [hr₀, Cslib.Probability.PMF.uniformOfFintype_apply]
    · intro r hr
      have hne : z ≠ (x : ZMod q) + bitsToZMod q r := by
        intro hEq
        apply hr
        exact hinj (hr₀.trans hEq).symm
      simp [hne]
  · rw [tsum_eq_zero_iff.mpr fun r => ?_, ENNReal.toReal_zero]
    have hlt : (equivFin n r : ℕ) < 2 ^ n := (equivFin n r).isLt
    have hsumlt : x + (equivFin n r : ℕ) < q := lt_of_lt_of_le (by omega) hq
    have hne : z ≠ (x : ZMod q) + bitsToZMod q r := by
      intro hEq
      apply hz
      have hval : z.val = x + (equivFin n r : ℕ) := by
        rw [hEq, bitsToZMod, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hsumlt]
      omega
    simp [hne]

/-- **Statistical Flooding Privacy of `c = x + r` over `ZMod q`:** masking a bounded secret
`x < 2 ^ k` with a `(k + s)`-bit `edaBit` over modulus `q ≥ 2 ^ (k + s) + 2 ^ k` shifts the
distribution of `c = x + r` from `0 + r` by statistical distance at most `x / 2 ^ (k + s)`. -/
theorem dist_add_bitsToZMod_le {q k s x : ℕ} [NeZero q]
    (hx : x < 2 ^ k) (hq : 2 ^ (k + s) + 2 ^ k ≤ q) :
    dist
        ((PMF.uniformOfFintype (BitString (k + s))).map
          (fun r => (x : ZMod q) + bitsToZMod q r))
        ((PMF.uniformOfFintype (BitString (k + s))).map (fun r => bitsToZMod q r)) ≤
      (x : ℝ) / (2 ^ (k + s) : ℝ) := by
  let p := (PMF.uniformOfFintype (BitString (k + s))).map
    (fun r => (x : ZMod q) + bitsToZMod q r)
  let qDist := (PMF.uniformOfFintype (BitString (k + s))).map (fun r => bitsToZMod q r)
  have hxq : x + 2 ^ (k + s) ≤ q := by omega
  have h0q : 0 + 2 ^ (k + s) ≤ q := by omega
  have hq0 : qDist = (PMF.uniformOfFintype (BitString (k + s))).map
      (fun r => ((0 : ℕ) : ZMod q) + bitsToZMod q r) := by
    simp [qDist]
  rw [show ((PMF.uniformOfFintype (BitString (k + s))).map
      (fun r => (x : ZMod q) + bitsToZMod q r)) = p from rfl,
    show ((PMF.uniformOfFintype (BitString (k + s))).map
      (fun r => bitsToZMod q r)) = qDist from rfl,
    Cslib.Probability.PMF.dist_eq_sum_filter_lt]
  have hp : ∀ z : ZMod q, (p z).toReal =
      if x ≤ z.val ∧ z.val < x + 2 ^ (k + s) then ((2 ^ (k + s) : ℕ) : ℝ)⁻¹ else 0 :=
    apply_map_add_bitsToZMod x hxq
  have hqVal : ∀ z : ZMod q, (qDist z).toReal =
      if 0 ≤ z.val ∧ z.val < 0 + 2 ^ (k + s) then ((2 ^ (k + s) : ℕ) : ℝ)⁻¹ else 0 := by
    intro z
    rw [hq0]
    exact apply_map_add_bitsToZMod 0 h0q z
  let S : Finset (ZMod q) := Finset.univ.filter (fun z => (qDist z).toReal < (p z).toReal)
  have hSsub : S ⊆ (Finset.range x).image (fun j => ((2 ^ (k + s) + j : ℕ) : ZMod q)) := by
    intro z hz
    have hlt := (Finset.mem_filter.mp hz).right
    rw [hp z, hqVal z] at hlt
    have hmem : x ≤ z.val ∧ z.val < x + 2 ^ (k + s) := by
      by_contra h
      simp only [h, ite_false] at hlt
      split_ifs at hlt <;> linarith [show (0 : ℝ) ≤ ((2 ^ (k + s) : ℕ) : ℝ)⁻¹ by positivity]
    have hnot : ¬ (0 ≤ z.val ∧ z.val < 0 + 2 ^ (k + s)) := by
      intro h
      simp only [hmem, h, lt_self_iff_false] at hlt
    have hge : 2 ^ (k + s) ≤ z.val := by omega
    have hj : z.val - 2 ^ (k + s) < x := by omega
    refine Finset.mem_image.mpr ⟨z.val - 2 ^ (k + s), Finset.mem_range.mpr hj, ?_⟩
    rw [Nat.add_sub_cancel' hge, ZMod.natCast_zmod_val]
  have hterm : ∀ z ∈ S, (p z).toReal - (qDist z).toReal ≤ ((2 ^ (k + s) : ℕ) : ℝ)⁻¹ := by
    intro z hz
    have hlt := (Finset.mem_filter.mp hz).right
    rw [hp z, hqVal z] at hlt ⊢
    split_ifs <;> linarith [show (0 : ℝ) ≤ ((2 ^ (k + s) : ℕ) : ℝ)⁻¹ by positivity]
  calc ∑ z ∈ S, ((p z).toReal - (qDist z).toReal)
      ≤ ∑ _z ∈ S, ((2 ^ (k + s) : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * ((2 ^ (k + s) : ℕ) : ℝ)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((Finset.range x).image (fun j => ((2 ^ (k + s) + j : ℕ) : ZMod q))).card : ℝ) *
          ((2 ^ (k + s) : ℕ) : ℝ)⁻¹ := by
        gcongr
    _ ≤ ((Finset.range x).card : ℝ) * ((2 ^ (k + s) : ℕ) : ℝ)⁻¹ := by
        gcongr
        exact Finset.card_image_le
    _ = (x : ℝ) / (2 ^ (k + s) : ℝ) := by
        simp [Finset.card_range, div_eq_mul_inv]

/-- Corollary: under `(k + s)`-bit `edaBit` masking (`x < 2 ^ k`, `2 ^ (k + s) + 2 ^ k ≤ q`),
the statistical distance is strictly less than `2 ^ (-s)`. -/
theorem dist_add_bitsToZMod_lt_inv_pow {q k s x : ℕ} [NeZero q]
    (hx : x < 2 ^ k) (hq : 2 ^ (k + s) + 2 ^ k ≤ q) :
    dist
        ((PMF.uniformOfFintype (BitString (k + s))).map
          (fun r => (x : ZMod q) + bitsToZMod q r))
        ((PMF.uniformOfFintype (BitString (k + s))).map (fun r => bitsToZMod q r)) <
      ((2 ^ s : ℕ) : ℝ)⁻¹ := by
  have hle := dist_add_bitsToZMod_le hx hq
  have hlt : (x : ℝ) / (2 ^ (k + s) : ℝ) < ((2 ^ s : ℕ) : ℝ)⁻¹ := by
    have hxR : (x : ℝ) < (2 : ℝ) ^ k := by
      have hkNat : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
      rw [← hkNat]
      exact Nat.cast_lt.mpr hx
    have hpow : (2 : ℝ) ^ (k + s) = (2 : ℝ) ^ k * (2 : ℝ) ^ s := pow_add 2 k s
    have hposk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hposs : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    rw [hpow, div_lt_iff₀ (mul_pos hposk hposs)]
    have hs : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ s := by push_cast; rfl
    rw [hs]
    have hprod : ((2 : ℝ) ^ s)⁻¹ * ((2 : ℝ) ^ k * (2 : ℝ) ^ s) = (2 : ℝ) ^ k := by
      field_simp
    linarith [hxR, hprod]
  exact lt_of_le_of_lt hle hlt

end Cslib.Crypto.Protocols.MPC
