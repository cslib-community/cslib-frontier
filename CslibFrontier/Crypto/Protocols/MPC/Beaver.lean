/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Crypto.Protocols.MPC.SharedMul
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.UniformRelabel

/-!
# Arithmetic Beaver Multiplication Triples, Online Privacy, and Tampered-Opening Attack

This module formalizes Beaver's circuit-randomization multiplication step over `ZMod p` together
with its semi-honest coalition privacy in the ideal triple-preprocessing hybrid model and an
explicit illustration of additive-error output-opening tampering against unauthenticated 2-party
Beaver multiplication:

1. **Beaver Triple Share Structure (`TripleShare`):** per-party additive shares `(a_i, b_i, c_i)`
   of a multiplication triple over `R`. Input share pairs `(x_i, y_i)` and broadcast masked
   openings `(d_i, e_i) = (x_i - a_i, y_i - b_i)` are represented directly as `R × R` using
   Mathlib's coordinatewise `AddCommGroup` structure.
2. **Ideal $m$-Party Triple Preprocessing (`beaverTripleFunctionality`, `beaverTripleSpec`,
   `beaverTripleWorld`):** an $m$-party generalization of the 2-party dealer ("2.5-party")
   functionality in [BonehShoup2023], Section 23.2.2 (building on circuit randomization via
   multiplication triples from [Beaver1991] and the $m$-party additive-share online model of
   [DamgardPastroSmartZakarias2012]). It samples uniform additive shares
   `(a_i, b_i, c_i)` over `ZMod p` conditioned on $\sum_i c_i = (\sum_i a_i) \cdot (\sum_i b_i)$,
   reusing
   `ProbComp.sampleAdditiveShares` from `CslibFrontier.Languages.Probabilistic.Sharing`. For every
   proper coalition `I ≠ Finset.univ`, the marginal distribution of `I`'s triple shares is uniform
   (`eval_restrict_beaverTripleFunctionality`).
3. **Beaver Online Share Multiplication (`beaverMulShare`, `beaverMulProtocol`, `beaverMulSim`,
   `perfectSemiHonestPrivateProper_beaverMul`):** synchronous $m$-party protocol over
   `CslibFrontier.Crypto.Protocols.MPC.Basic` and `CslibFrontier.Crypto.Protocols.MPC.Broadcast` in
   which the parties query `beaverTripleSpec p m`, broadcast their masked openings
   `localMaskedOpening`, and output additive shares summing to
   $(\sum_i x_i) \cdot (\sum_i y_i)$ (`sum_output_beaverMulProtocol`). We prove
   `PerfectSemiHonestPrivateProper` against every proper static coalition `I ≠ Finset.univ` with
   respect to `sharedMulFunctionality m` (exact equality of joint view-and-output distributions,
   with no polynomial-time simulator certificate).
4. **Additive-Error Tampered-Opening Attack Illustration (`tamperedOpening`,
   `tamperedOpeningExtract`, `tamperedOpeningReal`, `eval_tamperedOpeningReal`,
   `le_advantage_tamperedOpeningBitGame`):** motivated by the discussion of maliciously tampered
   openings in [BonehShoup2023], Section 23.2.4, we give an original concrete 2-party illustration
   showing what goes wrong if unauthenticated Beaver multiplication of `[z] = [x] * [0]` is
   followed by an unauthenticated output-share opening. Notice that `beaverMulProtocol` itself
   only produces output shares and has no output-broadcast round; if honest party `0` subsequently
   reveals its output share `z'₀ = beaverMulShare 0 (op₀ + tamperedOpening t₁) t₀` after party `1`
   substitutes `e'₁ = -b₁ + 1` in the masked-opening broadcast, the tampered transcript
   `(t₁, op₀, z'₀)` determines `x` identically (`tamperedOpeningExtract_eq`). The standalone
   `ProbComp (ZMod p)` experiment `tamperedOpeningReal` and the toy distinguishing games
   `tamperedOpeningTestOne`, `tamperedOpeningRealBitGame`, and `tamperedOpeningIdealBitGame`
   package this exact recovery against any input-independent guessing distribution
   `blindGuess : ProbComp (ZMod p)`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Beaver.TripleShare`: named structure for one party's additive shares
  `(a, b, c)` of a Beaver multiplication triple.
* `Cslib.Crypto.Protocols.MPC.Beaver.beaverTripleFunctionality`,
  `Cslib.Crypto.Protocols.MPC.Beaver.beaverTripleSpec`,
  `Cslib.Crypto.Protocols.MPC.Beaver.beaverTripleWorld`: $m$-party Beaver triple preprocessing
  functionality, oracle specification, and memoryless world.
* `Cslib.Crypto.Protocols.MPC.Beaver.localMaskedOpening`,
  `Cslib.Crypto.Protocols.MPC.Beaver.beaverMulShare`: local masked opening `(x_i - a_i, y_i - b_i)`
  and Beaver share multiplication step.
* `Cslib.Crypto.Protocols.MPC.Beaver.beaverMulSchedule`,
  `Cslib.Crypto.Protocols.MPC.Beaver.oracleBroadcastView`,
  `Cslib.Crypto.Protocols.MPC.Beaver.oracleBroadcastProtocol`,
  `Cslib.Crypto.Protocols.MPC.Beaver.beaverMulProtocol`,
  `Cslib.Crypto.Protocols.MPC.Beaver.beaverMulSim`: one-oracle-round, one-broadcast-round protocol
  combinator and synchronous $m$-party Beaver online multiplication protocol and proper-coalition
  simulator.
* `Cslib.Crypto.Protocols.MPC.Beaver.tamperedOpening`,
  `Cslib.Crypto.Protocols.MPC.Beaver.tamperedOpeningExtract`,
  `Cslib.Crypto.Protocols.MPC.Beaver.tamperedOpeningReal`,
  `Cslib.Crypto.Protocols.MPC.Beaver.tamperedOpeningTestOne`,
  `Cslib.Crypto.Protocols.MPC.Beaver.tamperedOpeningRealBitGame`,
  `Cslib.Crypto.Protocols.MPC.Beaver.tamperedOpeningIdealBitGame`: 2-party additive-error
  tampered-opening formula, standalone extraction experiment, and toy distinguishing games.

## Main results

* `Cslib.Crypto.Protocols.MPC.Beaver.eval_restrict_maskedAdditiveShares`,
  `Cslib.Crypto.Protocols.MPC.Beaver.mem_support_beaverTripleFunctionality_iff`,
  `Cslib.Crypto.Protocols.MPC.Beaver.eval_restrict_beaverTripleFunctionality`: generic
  proper-coalition marginal uniformity for masked additive shares, and support characterization
  and marginal uniformity of `beaverTripleFunctionality`.
* `Cslib.Crypto.Protocols.MPC.Beaver.sum_beaverMulShare`,
  `Cslib.Crypto.Protocols.MPC.Beaver.sum_beaverMulShare_eq_mul`: algebraic reconstruction of the
  product from Beaver output shares.
* `Cslib.Crypto.Protocols.MPC.Beaver.evalWith_oracleBroadcastProtocol`,
  `Cslib.Crypto.Protocols.MPC.Beaver.idealJoint_eq_realJoint_maskedOpening`,
  `Cslib.Crypto.Protocols.MPC.Beaver.sum_output_beaverMulProtocol`,
  `Cslib.Crypto.Protocols.MPC.Beaver.perfectSemiHonestPrivateProper_beaverMul`: shared evaluation
  and masked-opening simulation identities for one-oracle-round, one-broadcast-round protocols,
  together with output correctness and proper-coalition perfect semi-honest privacy of
  `beaverMulProtocol` in `beaverTripleWorld` for `sharedMulFunctionality m`.
* `Cslib.Crypto.Protocols.MPC.Beaver.tamperedOpeningExtract_eq`,
  `Cslib.Crypto.Protocols.MPC.Beaver.eval_tamperedOpeningReal`,
  `Cslib.Crypto.Protocols.MPC.Beaver.one_le_add_advantage_tamperedOpening`,
  `Cslib.Crypto.Protocols.MPC.Beaver.le_advantage_tamperedOpeningBitGame`: deterministic recovery
  of `x` when the output share is opened after an additive-error tampered opening, and `≥ 1 / 2`
  distinguishing advantage in the standalone hidden-bit game against any input-independent guess.

## References

* [D. Beaver, *Efficient Multiparty Protocols Using Circuit Randomization*][Beaver1991].
* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections
  23.2.2 and 23.2.4.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Beaver

open Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

/-! ### Beaver triple share structure -/

/-- One party's additive share `(a, b, c)` of a Beaver multiplication triple over `R`. -/
@[ext] structure TripleShare (R : Type) where
  /-- Additive share of the first random mask `a`. -/
  a : R
  /-- Additive share of the second random mask `b`. -/
  b : R
  /-- Additive share of the mask product `c = a * b`. -/
  c : R
  deriving DecidableEq, Fintype, Inhabited, Repr

/-! ### Ideal $m$-party Beaver triple preprocessing -/

/-- Randomized `m`-party Beaver triple preprocessing functionality over `ZMod p` (an `m`-party
generalization of the 2-party dealer in [BonehShoup2023], Section 23.2.2; cf. [Beaver1991];
[DamgardPastroSmartZakarias2012]): samples independent uniform additive share vectors
`a, b : Fin m → ZMod p` and uniform additive shares `c` summing to `(∑ i, a i) * (∑ i, b i)`. -/
noncomputable def beaverTripleFunctionality (p m : ℕ) [NeZero p] :
    Functionality m (fun _ => Unit) (fun _ => TripleShare (ZMod p)) := fun _ => do
  let a ← ProbComp.uniform (Fin m → ZMod p)
  let b ← ProbComp.uniform (Fin m → ZMod p)
  let c ← ProbComp.sampleAdditiveShares m ((∑ i : Fin m, a i) * (∑ i : Fin m, b i))
  return fun i => ⟨a i, b i, c i⟩

/-- `m`-ary oracle specification for Beaver triple preprocessing over `ZMod p`. -/
@[expose, reducible] def beaverTripleSpec (p m : ℕ) : MultiOracleSpec where
  Op := Unit
  arity _ := m
  Query _ _ := Unit
  Answer _ _ := TripleShare (ZMod p)

/-- Ideal memoryless world for `beaverTripleSpec p m` backed by `beaverTripleFunctionality p m`. -/
noncomputable def beaverTripleWorld (p m : ℕ) [NeZero p] :
    MultiOracleWorld (beaverTripleSpec p m) :=
  fun _ q => beaverTripleFunctionality p m q

/-- `beaverTripleFunctionality p m` is distributed as sampling uniform additive mask share pairs
`ab : Fin m → ZMod p × ZMod p`, invoking `sharedMulFunctionality m ab` to sample additive shares
of `(∑ i, (ab i).1) * (∑ i, (ab i).2)`, and assembling `fun i => ⟨(ab i).1, (ab i).2, c i⟩`. -/
theorem eval_beaverTripleFunctionality_eq_bind_sharedMul (p m : ℕ) [NeZero p] (u : Fin m → Unit) :
    ProbComp.eval (beaverTripleFunctionality p m u) =
      (PMF.uniformOfFintype (Fin m → ZMod p × ZMod p)).bind fun ab =>
        (ProbComp.eval (sharedMulFunctionality m ab)).map fun c i =>
          ⟨(ab i).1, (ab i).2, c i⟩ := by
  simp only [beaverTripleFunctionality, sharedMulFunctionality, bind_pure_comp, pmf_norm,
    ProbComp.eval_uniform]
  rw [← PMF.uniformOfFintype_bind_bind_equiv
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => ZMod p) (fun _ => ZMod p)).symm]
  rfl

/-- Support characterization for `beaverTripleFunctionality`: an `m`-tuple of triple shares lies in
the support if and only if `∑ i, (t i).c = (∑ i, (t i).a) * (∑ i, (t i).b)`. -/
theorem mem_support_beaverTripleFunctionality_iff {p m : ℕ} [NeZero p] [NeZero m]
    (u : Fin m → Unit) (t : Fin m → TripleShare (ZMod p)) :
    t ∈ (ProbComp.eval (beaverTripleFunctionality p m u)).support ↔
      (∑ i : Fin m, (t i).c) = (∑ i : Fin m, (t i).a) * (∑ i : Fin m, (t i).b) := by
  simp only [beaverTripleFunctionality, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    ProbComp.mem_support_sampleAdditiveShares_iff]
  constructor
  · rintro ⟨a, _, b, _, c, hc, rfl⟩
    exact hc
  · intro hc
    refine ⟨fun i => (t i).a, by simp [PMF.mem_support_iff],
      fun i => (t i).b, by simp [PMF.mem_support_iff],
      fun i => (t i).c, hc, ?_⟩
    ext i <;> rfl

/-- Every triple in the support of `beaverTripleFunctionality` satisfies the Beaver product
relation `∑ i, (t i).c = (∑ i, (t i).a) * (∑ i, (t i).b)`. -/
theorem sum_c_of_mem_support_beaverTripleFunctionality {p m : ℕ} [NeZero p] [NeZero m]
    {u : Fin m → Unit} {t : Fin m → TripleShare (ZMod p)}
    (ht : t ∈ (ProbComp.eval (beaverTripleFunctionality p m u)).support) :
    (∑ i : Fin m, (t i).c) = (∑ i : Fin m, (t i).a) * (∑ i : Fin m, (t i).b) :=
  (mem_support_beaverTripleFunctionality_iff u t).mp ht

/-- For every proper coalition `I ≠ Finset.univ`, sampling uniform per-party masks
`mask : Fin m → Mask` and additive shares `s` of `target mask` in a finite commutative group `G`,
and packing each party's pair `(mask i, s i)` through an equivalence `e : Mask × G ≃ Share`, yields
the uniform distribution on `(i : I) → Share` after restricting to `I`. -/
theorem eval_restrict_maskedAdditiveShares {m : ℕ}
    {Mask G Share : Type} [Fintype Mask] [Nonempty Mask] [AddCommGroup G] [Fintype G]
    [Fintype Share] [Nonempty Share] (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    (target : (Fin m → Mask) → G) (e : Mask × G ≃ Share) :
    ((PMF.uniformOfFintype (Fin m → Mask)).bind fun mask =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares m (target mask))).map fun s i =>
        e (mask i, s i)).map I.restrict =
      PMF.uniformOfFintype ((i : I) → Share) := by
  obtain ⟨j₀, _⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hI)
  have : NeZero m := ⟨Nat.ne_of_gt j₀.pos⟩
  rw [PMF.map_bind]
  have hs : ∀ mask : Fin m → Mask,
      ((ProbComp.eval (ProbComp.sampleAdditiveShares m (target mask))).map fun s i =>
        e (mask i, s i)).map I.restrict =
      (PMF.uniformOfFintype ((i : I) → G)).map fun sI i => e (I.restrict mask i, sI i) := by
    intro mask
    rw [PMF.map_comp, ← ProbComp.eval_restrict_sampleAdditiveShares I hI (target mask),
      PMF.map_comp]
    rfl
  simp_rw [hs]
  rw [PMF.uniformOfFintype_pi_bind_restrict (π := fun _ => Mask) I (fun maskI =>
    (PMF.uniformOfFintype ((i : I) → G)).map fun sI i => e (maskI i, sI i)),
    PMF.uniformOfFintype_bind_map]
  exact PMF.uniformOfFintype_map_equiv
    ((Equiv.arrowProdEquivProdArrow I (fun _ => Mask) (fun _ => G)).symm.trans
      (Equiv.piCongrRight fun _ => e))

/-- For every proper coalition `I ≠ Finset.univ`, the marginal distribution of `I`'s triple shares
in `beaverTripleFunctionality` is uniform on `(i : I) → TripleShare (ZMod p)`. -/
theorem eval_restrict_beaverTripleFunctionality {p m : ℕ} [NeZero p]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (u : Fin m → Unit) :
    (ProbComp.eval (beaverTripleFunctionality p m u)).map I.restrict =
      PMF.uniformOfFintype ((i : I) → TripleShare (ZMod p)) := by
  rw [eval_beaverTripleFunctionality_eq_bind_sharedMul]
  let e : (ZMod p × ZMod p) × ZMod p ≃ TripleShare (ZMod p) :=
    { toFun := fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩
      invFun := fun t => ((t.a, t.b), t.c)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  simpa only [sharedMulFunctionality, e, Equiv.coe_fn_mk] using
    eval_restrict_maskedAdditiveShares I hI
      (fun ab => (∑ i : Fin m, (ab i).1) * (∑ i : Fin m, (ab i).2)) e

/-! ### Beaver share multiplication step and algebraic reconstruction -/

/-- Party `i`'s local masked opening share `(x_i - a_i, y_i - b_i)`. -/
@[expose] def localMaskedOpening {R : Type} [Sub R] (xy : R × R) (t : TripleShare R) : R × R :=
  let (x, y) := xy
  (x - t.a, y - t.b)

/-- Party `i`'s local Beaver output share given public reconstructed masked opening `op = (d, e)`
and party `i`'s triple share `t = (a_i, b_i, c_i)` ([BonehShoup2023], Section 23.2.2, generalized
to `m` parties; [DamgardPastroSmartZakarias2012]; cf. [Beaver1991]): party `0` adds the
public product term `d * e` to `d * b_i + e * a_i + c_i`. -/
@[expose] def beaverMulShare {R : Type} [CommRing R] {m : ℕ}
    (i : Fin m) (op : R × R) (t : TripleShare R) : R :=
  let (d, e) := op
  (if i.val = 0 then d * e else 0) + d * t.b + e * t.a + t.c

/-- Sum of `beaverMulShare` across all `m` parties (`m > 0`). -/
theorem sum_beaverMulShare {R : Type} [CommRing R] {m : ℕ} [NeZero m]
    (op : R × R) (t : Fin m → TripleShare R) :
    (∑ i : Fin m, beaverMulShare i op (t i)) =
      op.1 * op.2 + op.1 * (∑ i : Fin m, (t i).b) + op.2 * (∑ i : Fin m, (t i).a) +
        ∑ i : Fin m, (t i).c := by
  simp only [beaverMulShare, Fin.val_eq_zero_iff, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Algebraic correctness of Beaver multiplication ([BonehShoup2023], Section 23.2.2, generalized
to `m` parties; [DamgardPastroSmartZakarias2012]; cf. [Beaver1991]): when
`op = ∑ i, localMaskedOpening (xy i) (t i)` and `∑ i, (t i).c = (∑ i, (t i).a) * (∑ i, (t i).b)`,
the output shares sum to `(∑ i, (xy i).1) * (∑ i, (xy i).2)`. -/
theorem sum_beaverMulShare_eq_mul {R : Type} [CommRing R] {m : ℕ} [NeZero m]
    (xy : Fin m → R × R) (t : Fin m → TripleShare R)
    (hc : (∑ i : Fin m, (t i).c) = (∑ i : Fin m, (t i).a) * (∑ i : Fin m, (t i).b)) :
    (∑ i : Fin m, beaverMulShare i (∑ j : Fin m, localMaskedOpening (xy j) (t j)) (t i)) =
      (∑ i : Fin m, (xy i).1) * (∑ i : Fin m, (xy i).2) := by
  rw [sum_beaverMulShare, hc]
  simp only [Prod.fst_sum, Prod.snd_sum, localMaskedOpening, Finset.sum_sub_distrib]
  ring

/-! ### One-oracle-round, one-broadcast-round protocols and masked-opening simulation -/

/-- Party `i`'s `PartyView` in a one-oracle-round, one-broadcast-round unit-coin protocol,
assembling its input `x_i`, oracle answer `ans_i`, and received broadcast vector `msgs`. -/
@[expose] def oracleBroadcastView {spec : MultiOracleSpec} (op : spec.Op)
    {Input Msg : Type} (i : Fin (spec.arity op)) (x_i : Input) (ans_i : spec.Answer op i)
    (msgs : Fin (spec.arity op) → Msg) :
    PartyView (fun _ => Input) (fun _ => Unit)
      (.oracle op (Function.Embedding.refl (Fin (spec.arity op))) ::
        allToAllSchedule (spec.arity op) (spec := spec) Msg) i where
  input := x_i
  coins := ()
  received := (Round.receivedOracleRefl (spec := spec) (op := op) i ans_i,
    receivedScheduleOfInbox (spec := spec) i msgs (allPairs (spec.arity op)))

/-- Deterministic (unit-coin) synchronous protocol performing one full-participation oracle call
`op` along `Function.Embedding.refl` followed by one all-to-all broadcast round
(`broadcastSteps`). -/
def oracleBroadcastProtocol {spec : MultiOracleSpec} (op : spec.Op)
    {Input Msg Out : Type} [AddCommMonoid Msg]
    (query : (i : Fin (spec.arity op)) → Input → spec.Query op i)
    (payload : (i : Fin (spec.arity op)) → Input → spec.Answer op i → Msg)
    (finish : (i : Fin (spec.arity op)) → (Fin (spec.arity op) → Msg) → spec.Answer op i → Out) :
    Protocol (spec.arity op) spec
      (.oracle op (Function.Embedding.refl (Fin (spec.arity op))) ::
        allToAllSchedule (spec.arity op) (spec := spec) Msg)
      (fun _ => Input) (fun _ => Unit) (fun _ => Out) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := spec.arity op) (spec := spec)
      (State := fun _ => Input × Unit) (Out := fun _ => Out)
      (op := op) (parties := Function.Embedding.refl (Fin (spec.arity op)))
      (sc := allToAllSchedule (spec.arity op) (spec := spec) Msg)
      (fun i st => query i st.1)
      (broadcastSteps (spec.arity op) (spec := spec) (Msg := Msg)
        (State := fun i => (Input × Unit) ×
          (Round.oracle (spec := spec) op
            (Function.Embedding.refl (Fin (spec.arity op)))).Received i)
        (Out := fun _ => Out)
        (fun i ((xi, _), recv) => payload i xi (recv i rfl))
        (fun i (_, recv) msgs => finish i msgs (recv i rfl)))

/-- Evaluating `oracleBroadcastProtocol` in any world `W` queries `W op` once, broadcasts
`payload j (x j) (ans j)` from every party `j`, and outputs `finish i msgs (ans i)`. -/
theorem evalWith_oracleBroadcastProtocol {spec : MultiOracleSpec} (op : spec.Op)
    {Input Msg Out : Type} [AddCommMonoid Msg]
    (query : (i : Fin (spec.arity op)) → Input → spec.Query op i)
    (payload : (i : Fin (spec.arity op)) → Input → spec.Answer op i → Msg)
    (finish : (i : Fin (spec.arity op)) → (Fin (spec.arity op) → Msg) → spec.Answer op i → Out)
    (W : MultiOracleWorld spec) (x : Fin (spec.arity op) → Input) :
    (oracleBroadcastProtocol op query payload finish).evalWith W x =
      (ProbComp.eval (W op (fun i => query i (x i)))).map fun ans =>
        let msgs : Fin (spec.arity op) → Msg := fun j => payload j (x j) (ans j)
        (fun i => oracleBroadcastView (spec := spec) op i (x i) (ans i) msgs,
         fun i => finish i msgs (ans i)) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin (spec.arity op) =>
    (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [oracleBroadcastProtocol, Steps.evalWith_oracle, evalWith_broadcastSteps,
    PMF.map_bind, PMF.pure_map]
  rw [PMF.map]
  refine congrArg (PMF.bind (ProbComp.eval (W op (fun i => query i (x i)))))
    (funext fun ans => congrArg PMF.pure ?_)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact PartyView.ext rfl rfl (Prod.ext (Round.deliverOracle_refl_eq (op := op) ans i) rfl)
  · simp only [Protocol.outputOfView, Steps.outputAt, outputAt_broadcastSteps]
    rfl

/-- Coalition perfect simulation identity for additive-masked Beaver-style online steps over finite
commutative groups `Mask` and `G`: given a preprocessing distribution sampling uniform masks
`mask : Fin m → Mask` and correlated additive shares `c` summing to `preTarget mask`, if
broadcasting `msgs j = x j - mask j` and outputting
`z i = baseTerm i (∑ j, msgs j) (mask i) + c i` always sums to `outTarget`, then for every
coalition `I : Finset (Fin m)` the ideal simulation sampling additive shares `z` of `outTarget`,
independent uniform masks `maskI` on `I`, and openings `msgsCompl` on `Iᶜ` matches the real joint
distribution of `I`'s views and all parties' output shares. -/
theorem idealJoint_eq_realJoint_maskedOpening {m : ℕ}
    {Mask G : Type} [AddCommGroup Mask] [Fintype Mask] [AddCommGroup G] [Fintype G]
    {View : Fin m → Type} (I : Finset (Fin m))
    (x : Fin m → Mask) (preTarget : (Fin m → Mask) → G) (outTarget : G)
    (baseTerm : Fin m → Mask → Mask → G)
    (mkView : (i : Fin m) → Mask → G → (Fin m → Mask) → View i)
    (hsum : ∀ (mask : Fin m → Mask) (c : Fin m → G),
      (∑ i : Fin m, c i) = preTarget mask →
      (∑ i : Fin m, (baseTerm i (∑ j : Fin m, (x j - mask j)) (mask i) + c i)) = outTarget) :
    ((ProbComp.eval (ProbComp.sampleAdditiveShares m outTarget)).bind fun z =>
      (PMF.uniformOfFintype ((i : I) → Mask)).bind fun maskI =>
        (PMF.uniformOfFintype ((j : (Iᶜ : Finset (Fin m))) → Mask)).map fun msgsCompl =>
          let msgs : Fin m → Mask := fun j =>
            if hj : j ∈ I then x j - maskI ⟨j, hj⟩ else msgsCompl ⟨j, Finset.mem_compl.mpr hj⟩
          let op : Mask := ∑ j : Fin m, msgs j
          (fun i : I => mkView i.val (maskI i) (z i.val - baseTerm i.val op (maskI i)) msgs,
           z)) =
    ((PMF.uniformOfFintype (Fin m → Mask)).bind fun mask =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares m (preTarget mask))).map fun c =>
        let msgs : Fin m → Mask := fun j => x j - mask j
        let op : Mask := ∑ j : Fin m, msgs j
        (fun i : I => mkView i.val (mask i.val) (c i.val) msgs,
         fun i : Fin m => baseTerm i op (mask i) + c i)) := by
  classical
  cases m with
  | zero =>
    have : IsEmpty I := ⟨fun i => Fin.elim0 i.val⟩
    ext p
    have h : ∀ μ : PMF (((i : I) → View i.val) × (Fin 0 → G)), μ p = 1 := fun μ => by
      have ht := μ.tsum_coe
      rw [tsum_eq_single p fun q hq => absurd (Subsingleton.elim q p) hq] at ht
      exact ht
    exact (h _).trans (h _).symm
  | succ m =>
    let j₀ : Fin (m + 1) := 0
    let E : Finset (Fin (m + 1)) := Finset.univ.erase j₀
    simp only [pmf_norm, ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀,
      PMF.uniformOfFintype_bind_map]
    relabel_uniform
      (fun q : (Fin (m + 1) → Mask) × ((k : E) → G) =>
        let (mask, cE) := q
        let op : Mask := ∑ j : Fin (m + 1), (x j - mask j)
        (fun k : E => baseTerm k.val op (mask k.val) + cE k,
         I.restrict mask, Iᶜ.restrict fun j => x j - mask j)) with q
    · rintro ⟨m₁, cE₁⟩ ⟨m₂, cE₂⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hc, hmI, hC⟩
      have hm : m₁ = m₂ := funext fun j => if hj : j ∈ I then congrFun hmI ⟨j, hj⟩ else
        sub_right_inj.mp (congrFun hC ⟨j, Finset.mem_compl.mpr hj⟩)
      subst hm
      exact Prod.ext rfl (funext fun k => add_left_cancel (congrFun hc k))
    · have hIcard : I.card + Iᶜ.card = m + 1 := by simp
      simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← pow_add, hIcard, mul_comm]
    · rcases q with ⟨mask, cE⟩
      dsimp only [Finset.restrict]
      simp only [dite_eq_ite, ite_self]
      let c := ProbComp.completeSharesErase j₀ (preTarget mask) cE
      let msgs : Fin (m + 1) → Mask := fun j => x j - mask j
      let op : Mask := ∑ j : Fin (m + 1), msgs j
      let z : Fin (m + 1) → G := fun i => baseTerm i op (mask i) + c i
      have hzE : (fun k : E => baseTerm k.val op (mask k.val) + cE k) = E.restrict z := by
        ext ⟨k, hk⟩
        simp [Finset.restrict, z, c, ProbComp.completeSharesErase, (Finset.mem_erase.mp hk).1]
      have hz_eq :
          ProbComp.completeSharesErase j₀ outTarget
            (fun k : E => baseTerm k.val op (mask k.val) + cE k) = z := by
        rw [hzE]
        exact ProbComp.completeSharesErase_restrict_erase j₀
          (hsum mask c (ProbComp.sum_completeSharesErase j₀ _ cE))
      refine Prod.ext (funext fun ⟨i, _⟩ => congrArg (mkView i (mask i) · msgs) ?_) hz_eq.symm
      rw [hz_eq]
      exact (add_sub_cancel_left (baseTerm i op (mask i)) (c i)).symm

/-! ### Synchronous $m$-party Beaver online multiplication protocol and privacy -/

/-- Schedule for `beaverMulProtocol p m`: one joint `beaverTripleSpec p m` preprocessing call
followed by an all-to-all broadcast of `ZMod p × ZMod p`. -/
@[expose, reducible] def beaverMulSchedule (p m : ℕ) : Schedule m (beaverTripleSpec p m) :=
  .oracle () (Function.Embedding.refl (Fin m)) ::
    allToAllSchedule m (spec := beaverTripleSpec p m) (ZMod p × ZMod p)

/-- Synchronous `m`-party Beaver online multiplication protocol in the `beaverTripleSpec p m`-hybrid
model (generalizing [BonehShoup2023], Section 23.2.2 to `m` parties;
[DamgardPastroSmartZakarias2012]; cf. [Beaver1991]):
1. All `m` parties invoke `beaverTripleSpec p m` to receive triple shares `t_i = (a_i, b_i, c_i)`.
2. Each party `i` broadcasts `localMaskedOpening xy_i t_i = (x_i - a_i, y_i - b_i)`.
3. Each party `i` sums the received openings `op = ∑ j, msgs j` and outputs
   `beaverMulShare i op t_i`. -/
def beaverMulProtocol (p m : ℕ) :
    Protocol m (beaverTripleSpec p m) (beaverMulSchedule p m)
      (fun _ => ZMod p × ZMod p) (fun _ => Unit) (fun _ => ZMod p) :=
  oracleBroadcastProtocol (spec := beaverTripleSpec p m) ()
    (fun _ _ => ())
    (fun _ => localMaskedOpening)
    (fun i msgs ti => beaverMulShare i (∑ j : Fin m, msgs j) ti)

/-- Output correctness of `beaverMulProtocol` (`m > 0`): on every execution in the support of
`beaverTripleWorld p m`, the parties' outputs sum to `(∑ i, (xy i).1) * (∑ i, (xy i).2)`. -/
theorem sum_output_beaverMulProtocol {p m : ℕ} [NeZero p] [NeZero m]
    (xy : Fin m → ZMod p × ZMod p)
    {res : ((i : Fin m) → PartyView (fun _ => ZMod p × ZMod p) (fun _ => Unit)
        (beaverMulSchedule p m) i) × ((i : Fin m) → ZMod p)}
    (hres : res ∈ ((beaverMulProtocol p m).evalWith (beaverTripleWorld p m) xy).support) :
    (∑ i : Fin m, res.2 i) = (∑ i : Fin m, (xy i).1) * (∑ i : Fin m, (xy i).2) := by
  rw [beaverMulProtocol, evalWith_oracleBroadcastProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨t, ht, rfl⟩ := hres
  exact sum_beaverMulShare_eq_mul xy t (sum_c_of_mem_support_beaverTripleFunctionality ht)

/-- Proper-coalition simulator for `beaverMulProtocol p m` (generalizing [BonehShoup2023],
Section 23.2.2 to `m` parties; cf. [Beaver1991]): samples independent uniform masks
`aI, bI` for corrupted parties `i ∈ I` and independent uniform masked openings `msgsCompl` for
honest parties `j ∈ Iᶜ`, computes the public sum `op = ∑ j, msgs j`, and sets each corrupted
party's `c_i` share so that `beaverMulShare i op t_i = zI i`. -/
noncomputable def beaverMulSim (p m : ℕ) [NeZero p] (I : Finset (Fin m)) :
    CoalitionSimulator (beaverMulSchedule p m)
      (fun _ => ZMod p × ZMod p) (fun _ => Unit) (fun _ => ZMod p) I :=
  fun xyI zI => do
    let aI ← ProbComp.uniform ((i : I) → ZMod p)
    let bI ← ProbComp.uniform ((i : I) → ZMod p)
    let msgsCompl ← ProbComp.uniform ((j : (Iᶜ : Finset (Fin m))) → ZMod p × ZMod p)
    let msgs : Fin m → ZMod p × ZMod p := fun j =>
      if hj : j ∈ I then
        ((xyI ⟨j, hj⟩).1 - aI ⟨j, hj⟩, (xyI ⟨j, hj⟩).2 - bI ⟨j, hj⟩)
      else
        msgsCompl ⟨j, Finset.mem_compl.mpr hj⟩
    let op : ZMod p × ZMod p := ∑ j : Fin m, msgs j
    return fun i =>
      oracleBroadcastView (spec := beaverTripleSpec p m) () i.val (xyI i)
        { a := aI i
          b := bI i
          c := zI i - ((if i.val.val = 0 then op.1 * op.2 else 0) +
            op.1 * bI i + op.2 * aI i) }
        msgs

/-- Perfect semi-honest privacy of `beaverMulProtocol p m` in `beaverTripleWorld p m` against every
proper static coalition `I ≠ Finset.univ` (`I.card < m`), realizing `sharedMulFunctionality m`
over `ZMod p` (generalizing [BonehShoup2023], Section 23.2.2 to `m` parties; cf. [Beaver1991]). -/
theorem perfectSemiHonestPrivateProper_beaverMul (p m : ℕ) [NeZero p] :
    PerfectSemiHonestPrivateProper (beaverMulProtocol p m) (beaverTripleWorld p m)
      (sharedMulFunctionality m) (beaverMulSim p m) := by
  intro I hI xy
  obtain ⟨j₀, _⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hI)
  have : NeZero m := ⟨Nat.ne_of_gt j₀.pos⟩
  let baseTerm (i : Fin m) (op ab_i : ZMod p × ZMod p) : ZMod p :=
    (if i.val = 0 then op.1 * op.2 else 0) + op.1 * ab_i.2 + op.2 * ab_i.1
  simp only [pmf_norm, Protocol.realJoint, beaverMulProtocol, evalWith_oracleBroadcastProtocol,
    beaverTripleWorld, eval_beaverTripleFunctionality_eq_bind_sharedMul, idealJoint,
    sharedMulFunctionality, beaverMulSim, bind_pure_comp, ProbComp.eval_uniform]
  refine Eq.trans ?_ (idealJoint_eq_realJoint_maskedOpening (G := ZMod p) I xy
    (fun ab => (∑ i : Fin m, (ab i).1) * (∑ i : Fin m, (ab i).2))
    ((∑ i : Fin m, (xy i).1) * (∑ i : Fin m, (xy i).2))
    baseTerm
    (fun i ab_i c_i msgs => oracleBroadcastView (spec := beaverTripleSpec p m) ()
      i (xy i) ⟨ab_i.1, ab_i.2, c_i⟩ msgs)
    (fun ab c hc => by
      simpa only [baseTerm, beaverMulShare, localMaskedOpening, Prod.sub_def] using
        sum_beaverMulShare_eq_mul xy (fun i => ⟨(ab i).1, (ab i).2, c i⟩) hc))
  congr 1 with z : 1
  rw [← PMF.uniformOfFintype_bind_bind_equiv
    (Equiv.arrowProdEquivProdArrow I (fun _ => ZMod p) (fun _ => ZMod p)).symm]
  rfl

/-! ### Additive-error tampered-opening attack illustration on unauthenticated 2-party Beaver
multiplication -/

/-- Malicious party `1`'s tampered masked opening in 2-party Beaver multiplication of `[x] * [0]`
(motivated by [BonehShoup2023], Section 23.2.4): holding input `(0, 0)` and triple share `t₁`,
party `1` adds an additive error `1` to its second opening coordinate `-t₁.b`. -/
@[expose] def tamperedOpening {R : Type} [AddGroup R] [One R]
    (t₁ : TripleShare R) : R × R :=
  (-t₁.a, -t₁.b + 1)

/-- Malicious party `1`'s deterministic extraction formula recovering party `0`'s secret input `x`
from party `0`'s masked opening `op₀` and opened Beaver output share `z'₀` (assuming the output
share `z'₀` is subsequently revealed). -/
@[expose] def tamperedOpeningExtract {R : Type} [CommRing R]
    (t₁ : TripleShare R) (op₀ : R × R) (z'₀ : R) : R :=
  let op := op₀ + tamperedOpening t₁
  z'₀ + (op.1 * t₁.b + op.2 * t₁.a + t₁.c)

/-- Algebraic identity behind the additive-error tampered-opening attack (original 2-party
illustration of output-opening tampering, motivated by [BonehShoup2023], Section 23.2.4): for every
valid 2-party Beaver triple `t` (`c₀ + c₁ = (a₀ + a₁) * (b₀ + b₁)`), if honest party `0`'s output
share `z'₀` is opened after party `1` broadcasts `tamperedOpening (t 1)`, then
`tamperedOpeningExtract` recovers honest party `0`'s private input `x` identically. -/
theorem tamperedOpeningExtract_eq {R : Type} [CommRing R]
    (x : R) (t : Fin 2 → TripleShare R)
    (hc : (t 0).c + (t 1).c = ((t 0).a + (t 1).a) * ((t 0).b + (t 1).b)) :
    let op₀ := localMaskedOpening (x, 0) (t 0)
    let z'₀ := beaverMulShare (m := 2) 0 (op₀ + tamperedOpening (t 1)) (t 0)
    tamperedOpeningExtract (t 1) op₀ z'₀ = x := by
  dsimp only [tamperedOpeningExtract, beaverMulShare, localMaskedOpening, tamperedOpening]
  simp only [Fin.val_zero, ↓reduceIte, Prod.fst_add, Prod.snd_add, zero_sub]
  linear_combination hc

/-- Standalone 2-party tampered-opening experiment on `[z] = [x] * [0]` over `ZMod p` (assuming
an unauthenticated output-share opening `z'₀`): samples a fresh triple from
`beaverTripleFunctionality p 2`, computes honest party `0`'s masked opening `op₀` and opened
output share `z'₀` on `(x, 0)` against `tamperedOpening (t 1)`, and outputs party `1`'s extracted
value. -/
noncomputable def tamperedOpeningReal (p : ℕ) [NeZero p] (x : ZMod p) : ProbComp (ZMod p) := do
  let t ← beaverTripleFunctionality p 2 (fun _ => ())
  let op₀ := localMaskedOpening (x, 0) (t 0)
  let z'₀ := beaverMulShare (m := 2) 0 (op₀ + tamperedOpening (t 1)) (t 0)
  return tamperedOpeningExtract (t 1) op₀ z'₀

/-- Exact secret recovery: `tamperedOpeningReal p x` outputs `x` with probability `1`. -/
@[simp] theorem eval_tamperedOpeningReal (p : ℕ) [NeZero p] (x : ZMod p) :
    ProbComp.eval (tamperedOpeningReal p x) = PMF.pure x := by
  simp only [tamperedOpeningReal, bind_pure_comp, ProbComp.eval_map]
  refine (PMF.map_congr_on_support _ _ (fun _ => x) fun t ht => ?_).trans (PMF.map_const _ x)
  have hc := sum_c_of_mem_support_beaverTripleFunctionality ht
  simp only [Fin.sum_univ_two] at hc
  exact tamperedOpeningExtract_eq x t hc

/-- Toy distinguishing test checking whether a candidate value equals `1 : ZMod p`. -/
noncomputable def tamperedOpeningTestOne (p : ℕ) (prog : ProbComp (ZMod p)) : Game :=
  ProbComp.eval do
    let g ← prog
    return decide (g = (1 : ZMod p))

/-- Original standalone `Game` illustration: for `2 ≤ p` and any `x`-independent guessing
program `blindGuess : ProbComp (ZMod p)`, the sum of distinguishing advantages of
`tamperedOpeningTestOne` between `tamperedOpeningReal p 0` / `tamperedOpeningReal p 1` and
`blindGuess` is at least `1`. -/
theorem one_le_add_advantage_tamperedOpening {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (blindGuess : ProbComp (ZMod p)) :
    (1 : ℝ≥0) ≤
      Game.advantage (tamperedOpeningTestOne p (tamperedOpeningReal p 0))
        (tamperedOpeningTestOne p blindGuess) +
      Game.advantage (tamperedOpeningTestOne p (tamperedOpeningReal p 1))
        (tamperedOpeningTestOne p blindGuess) := by
  have : Fact (1 < p) := ⟨hp⟩
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hreal0 : tamperedOpeningTestOne p (tamperedOpeningReal p 0) = PMF.pure false := by
    simp [tamperedOpeningTestOne, bind_pure_comp, h01]
  have hreal1 : tamperedOpeningTestOne p (tamperedOpeningReal p 1) = PMF.pure true := by
    simp [tamperedOpeningTestOne, bind_pure_comp]
  have h1 : Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
    rw [Game.advantage_pure_false_left]
    simp [Game.succProbability]
  calc (1 : ℝ≥0)
      = Game.advantage (tamperedOpeningTestOne p (tamperedOpeningReal p 0))
          (tamperedOpeningTestOne p (tamperedOpeningReal p 1)) := by
          rw [hreal0, hreal1, h1]
    _ ≤ Game.advantage (tamperedOpeningTestOne p (tamperedOpeningReal p 0))
          (tamperedOpeningTestOne p blindGuess) +
        Game.advantage (tamperedOpeningTestOne p blindGuess)
          (tamperedOpeningTestOne p (tamperedOpeningReal p 1)) :=
          Game.advantage_triangle _ _ _
    _ = Game.advantage (tamperedOpeningTestOne p (tamperedOpeningReal p 0))
          (tamperedOpeningTestOne p blindGuess) +
        Game.advantage (tamperedOpeningTestOne p (tamperedOpeningReal p 1))
          (tamperedOpeningTestOne p blindGuess) := by
          rw [Game.advantage_comm (tamperedOpeningTestOne p blindGuess)]

/-- Standalone hidden-bit game for `tamperedOpeningReal`: samples a uniform secret bit `b` for
party `0`'s input `x ∈ {0, 1}`, runs `tamperedOpeningReal p x`, and tests whether the extracted
value equals `x`. -/
noncomputable def tamperedOpeningRealBitGame (p : ℕ) [NeZero p] : Game :=
  ProbComp.eval do
    let b ← ProbComp.uniform Bool
    let x : ZMod p := if b then 1 else 0
    let guess ← tamperedOpeningReal p x
    return decide (guess = x)

/-- Standalone reference hidden-bit game for an input-independent guessing program
`blindGuess : ProbComp (ZMod p)` that does not depend on the secret bit `b`. -/
noncomputable def tamperedOpeningIdealBitGame (p : ℕ) (blindGuess : ProbComp (ZMod p)) : Game :=
  ProbComp.eval do
    let b ← ProbComp.uniform Bool
    let x : ZMod p := if b then 1 else 0
    let guess ← blindGuess
    return decide (guess = x)

/-- Original standalone `Game` illustration: for every modulus `p ≥ 2` and every
input-independent guessing program `blindGuess : ProbComp (ZMod p)`, `tamperedOpeningRealBitGame p`
achieves distinguishing advantage at least `1 / 2` over `tamperedOpeningIdealBitGame p blindGuess`.
-/
theorem le_advantage_tamperedOpeningBitGame {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (blindGuess : ProbComp (ZMod p)) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage (tamperedOpeningRealBitGame p) (tamperedOpeningIdealBitGame p blindGuess) := by
  have : Fact (1 < p) := ⟨hp⟩
  have hreal : tamperedOpeningRealBitGame p = PMF.pure true := by
    simp only [pmf_norm, tamperedOpeningRealBitGame, bind_pure_comp, eval_tamperedOpeningReal,
      decide_true]
    exact PMF.bind_const _ (PMF.pure true)
  have hideal_le : (tamperedOpeningIdealBitGame p blindGuess) true ≤ (2 : ℝ≥0∞)⁻¹ := by
    simp only [tamperedOpeningIdealBitGame, bind_pure_comp, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_uniform, PMF.map]
    rw [PMF.bind_comm]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro g _
    rw [PMF.bind_apply, tsum_bool]
    by_cases hg0 : g = 0
    · simp [PMF.uniformOfFintype_apply, hg0]
    · by_cases hg1 : g = 1
      · simp [PMF.uniformOfFintype_apply, hg1]
      · simp [PMF.uniformOfFintype_apply, hg0, hg1]
  rw [← NNReal.coe_le_coe, Game.coe_advantage, hreal]
  have hsucc_real : (Game.succProbability (PMF.pure true) : ℝ) = 1 := by
    simp [Game.succProbability]
  have hsucc_ideal :
      (Game.succProbability (tamperedOpeningIdealBitGame p blindGuess) : ℝ) ≤ 1 / 2 := by
    rw [Game.coe_succProbability]
    have htr := ENNReal.toReal_mono (by simp) hideal_le
    simpa [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div] using htr
  rw [hsucc_real, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
  linarith [le_abs_self (1 - (Game.succProbability (tamperedOpeningIdealBitGame p blindGuess) : ℝ))]

end Cslib.Crypto.Protocols.MPC.Beaver
