/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCTR.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSymEnc
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle Multi-Block CTR-Mode Encryption: `BF-ROM` and `AI-ROM` Bounds

Concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` IND$-CPA and left-vs-right IND-CPA bounds for
salted `L`-block CTR encryption over `BitString m`, plus asymptotic `Negligible` security for
canonical `n`-bit parameters (`Salt n = K n = Nonce n = BitString n`, `m n = n`, `S n <= 2 ^ n`).

Both the `BF-ROM` and `AI-ROM` bounds reduce to `CslibFrontier.Crypto.Models.AIROM.SaltedSymEnc`
via `ProbOracleComp.simulate` and a currying equivalence that groups the `L` counter blocks under
each `(a, k, iv)` into a single `BitString (L * m)` word. Under a `P`-bit-fixing oracle `O` on
`Salt x K x Nonce x Fin L`, at most `P` triples `(a, k, iv)` contain a fixed counter block, and
all remaining triples remain independent and uniform in `BitString (L * m)` (using
`Cslib.Crypto.AIROM.BitFixingOracle.toPMF_eq_pi`, `Cslib.Probability.PMF.pi_bind`, and
`Cslib.Probability.PMF.pi_uniformOfFintype`). Lifting an `AIROMAdversary` directly across the
currying equivalence yields exact game equalities with `SaltedSymEnc`, so the `AI-ROM` bounds
delegate with the tighter experiment query bound `(q + 1) * T + q` (independent of `L`) and
asymptotic `Negligible` security holds without requiring `PolynomiallyBounded L`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedCTRRealRand_le`: `(P, T)`-`BF-ROM` IND$-CPA bound
  `P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 / |Nonce|`.
* `Cslib.Crypto.AIROM.bfrom_saltedCTRLR_le`: `(P, T)`-`BF-ROM` LR IND-CPA bound
  `P / (|Salt| * |K|) + 2 * ((q + 1) * T) / |K| + q.choose 2 / |Nonce|`.
* `Cslib.Crypto.AIROM.airom_saltedCTRRealRand_le`,
  `Cslib.Crypto.AIROM.airom_saltedCTRRealRand_le_sqrt`: concrete and balanced square-root
  `(S, T)`-`AI-ROM` IND$-CPA bounds.
* `Cslib.Crypto.AIROM.airom_saltedCTRLR_le`,
  `Cslib.Crypto.AIROM.airom_saltedCTRLR_le_sqrt`: concrete and balanced square-root
  `(S, T)`-`AI-ROM` LR IND-CPA bounds.
* `Cslib.Crypto.AIROM.negligible_airom_saltedCTRRealRand`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedCTRLR`: asymptotic `Negligible` security.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Block Currying and Bit-Fixing Pushforward -/

private def blockEquiv (L m : ℕ) : (Fin L → BitString m) ≃ BitString (L * m) :=
  (Equiv.curry (Fin L) (Fin m) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

private theorem blockEquiv_add {L m : ℕ} (x y : Fin L → BitString m) :
    blockEquiv L m (x + y) = blockEquiv L m x + blockEquiv L m y :=
  funext fun _ => rfl

private def curryOracle {Salt K Nonce : Type} (L m : ℕ) :
    (Salt × K × Nonce × Fin L → BitString m) ≃ (Salt × K × Nonce → BitString (L * m)) where
  toFun H t := blockEquiv L m fun i => H (t.1, t.2.1, t.2.2, i)
  invFun H' x := (blockEquiv L m).symm (H' (x.1, x.2.1, x.2.2.1)) x.2.2.2
  left_inv H := funext fun ⟨a, k, iv, i⟩ => by
    change (blockEquiv L m).symm (blockEquiv L m fun j => H (a, k, iv, j)) i = H (a, k, iv, i)
    rw [Equiv.symm_apply_apply]
  right_inv H' := funext fun ⟨a, k, iv⟩ => by
    change blockEquiv L m (fun i => (blockEquiv L m).symm (H' (a, k, iv)) i) = H' (a, k, iv)
    exact (blockEquiv L m).apply_symm_apply (H' (a, k, iv))

private theorem map_curryOracle_eq_pi {Salt K Nonce : Type} {L m P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype Nonce] [DecidableEq Nonce]
    (O : BitFixingOracle (Salt × K × Nonce × Fin L) (BitString m) P) :
    O.toPMF.map (curryOracle L m) = Probability.PMF.pi fun t =>
      (Probability.PMF.pi fun i : Fin L =>
        if (t.1, t.2.1, t.2.2, i) ∈ O.fixed then PMF.pure (O.vals (t.1, t.2.1, t.2.2, i))
        else PMF.uniformOfFintype (BitString m)).map (blockEquiv L m) := by
  let eD : Salt × K × Nonce × Fin L ≃ (Salt × K × Nonce) × Fin L :=
    ⟨fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2),
      fun _ => rfl, fun _ => rfl⟩
  ext H'
  rw [PMF.map_apply, tsum_eq_single ((curryOracle L m).symm H')]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, BitFixingOracle.toPMF_eq_pi,
      Probability.PMF.pi_apply]
    refine (Fintype.prod_equiv eD _ (fun p =>
      (if (p.1.1, p.1.2.1, p.1.2.2, p.2) ∈ O.fixed then
        PMF.pure (O.vals (p.1.1, p.1.2.1, p.1.2.2, p.2))
      else PMF.uniformOfFintype (BitString m)) ((blockEquiv L m).symm (H' p.1) p.2))
      fun _ => rfl).trans ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [PMF.map_apply, tsum_eq_single ((blockEquiv L m).symm (H' t))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, Probability.PMF.pi_apply]
    · exact fun f hf => ite_eq_right fun h => hf ((Equiv.symm_apply_eq _).mpr h).symm
  · exact fun H hH => ite_eq_right fun h => hH ((Equiv.symm_apply_eq _).mpr h).symm

private theorem map_curryOracle_eq_bind_bfo {Salt K Nonce : Type} {L m P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype Nonce] [DecidableEq Nonce]
    (O : BitFixingOracle (Salt × K × Nonce × Fin L) (BitString m) P) :
    let badT : Finset (Salt × K × Nonce) := O.fixed.image fun x => (x.1, x.2.1, x.2.2.1)
    let hcard : badT.card ≤ P := Finset.card_image_le.trans O.card_le
    O.toPMF.map (curryOracle L m) =
      (O.toPMF.map (curryOracle L m)).bind fun v =>
        (⟨badT, hcard, v⟩ : BitFixingOracle (Salt × K × Nonce) (BitString (L * m)) P).toPMF := by
  intro badT hcard
  rw [map_curryOracle_eq_pi O]
  simp_rw [BitFixingOracle.toPMF_eq_pi]
  rw [← Probability.PMF.pi_bind _ fun d y =>
    if d ∈ badT then PMF.pure y else PMF.uniformOfFintype (BitString (L * m))]
  refine congrArg Probability.PMF.pi (funext fun t => ?_)
  by_cases ht : t ∈ badT
  · simp only [ht, ↓reduceIte, PMF.bind_pure]
  · have hnot (i : Fin L) : (t.1, t.2.1, t.2.2, i) ∉ O.fixed := fun hi =>
      ht (Finset.mem_image.mpr ⟨(t.1, t.2.1, t.2.2, i), hi, rfl⟩)
    simp only [ht, hnot, ↓reduceIte, PMF.bind_const, Probability.PMF.pi_uniformOfFintype,
      Probability.PMF.uniformOfFintype_map_equiv]

/-! ### Reduction from Multi-Block CTR to Single-Block `SaltedSymEnc` -/

private noncomputable def liftCTRAdv {Salt K Nonce Req Req' State : Type} {L m : ℕ}
    (encReq : Req → Req')
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool)) :
    Salt × Option (State × Nonce × BitString (L * m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce => BitString (L * m)) ((Req' × State) ⊕ Bool) :=
  fun (a, st) =>
    let st' := st.map fun (s, iv, ct) => (s, iv, (blockEquiv L m).symm ct)
    let resp := ProbOracleComp.simulate
      (fun q : Salt × K × Nonce × Fin L =>
        (fun w => (blockEquiv L m).symm w q.2.2.2) <$> ProbOracleComp.query (q.1, q.2.1, q.2.2.1))
      (B (a, st'))
    (fun r => match r with
      | Sum.inl (req, s) => Sum.inl (encReq req, s)
      | Sum.inr b => Sum.inr b) <$> resp

private theorem isQueryBounded_liftCTRAdv {Salt K Nonce Req Req' State : Type} {L m T : ℕ}
    (encReq : Req → Req')
    {B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (liftCTRAdv encReq B c).IsQueryBounded T := fun (a, st) => by
  have hh (q : Salt × K × Nonce × Fin L) :
      ((fun w : BitString (L * m) => (blockEquiv L m).symm w q.2.2.2) <$>
        ProbOracleComp.query (spec := fun _ : Salt × K × Nonce => BitString (L * m))
          (q.1, q.2.1, q.2.2.1)).IsQueryBounded 1 :=
    (IsQueryBounded.query (q.1, q.2.1, q.2.2.1)).bind fun _ => .pure _ 0
  dsimp only [liftCTRAdv]
  rw [map_eq_bind_pure_comp]
  exact (((hB _).simulate hh).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero _).le

private theorem run_liftCTRAdv {Salt K Nonce Req Req' State : Type} {L m : ℕ}
    (encReq : Req → Req')
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool))
    (H : Salt × K × Nonce × Fin L → BitString m) (a : Salt)
    (st : Option (State × Nonce × (Fin L → BitString m))) :
    ((liftCTRAdv encReq B (a, st.map fun (s, iv, ct) => (s, iv, blockEquiv L m ct))).run
      fun x => pure (curryOracle L m H x)) =
      (fun r => match r with
        | Sum.inl (req, s) => Sum.inl (encReq req, s)
        | Sum.inr b => Sum.inr b) <$> ((B (a, st)).run fun x => pure (H x)) := by
  have hst : (st.map fun (s, iv, ct) => (s, iv, blockEquiv L m ct)).map
      (fun (s, iv, ct) => (s, iv, (blockEquiv L m).symm ct)) = st := by
    cases st <;> simp
  simp only [liftCTRAdv, hst, ProbOracleComp.run_map, ProbOracleComp.run_simulate]
  congr 1
  have horacle : (fun q : Salt × K × Nonce × Fin L =>
      (((fun w => (blockEquiv L m).symm w q.2.2.2) <$>
        ProbOracleComp.query (spec := fun _ : Salt × K × Nonce => BitString (L * m))
          (q.1, q.2.1, q.2.2.1)).run fun x => pure (curryOracle L m H x))) =
      fun q => pure (H q) := funext fun ⟨a', k', iv', i'⟩ => by
    simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure]
    change pure ((blockEquiv L m).symm (blockEquiv L m fun j => H (a', k', iv', j)) i') = _
    rw [Equiv.symm_apply_apply]
  exact congrArg (fun o => (B (a, st)).run o) horacle

private theorem eval_realLoop_eq_symEnc {Salt K Nonce Req Req' State : Type} {L m : ℕ}
    [Fintype Nonce] [Nonempty Nonce] (encReq : Req → Req')
    (sel : Req → Fin L → BitString m) (sel' : Req' → BitString (L * m))
    (hsel : ∀ req, sel' (encReq req) = blockEquiv L m (sel req))
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool))
    (H : Salt × K × Nonce × Fin L → BitString m) (a : Salt) (k : K) :
    ∀ (r : ℕ) (st : Option (State × Nonce × (Fin L → BitString m))),
      ProbComp.eval ((saltedCTRRealLoop sel a k B r st).run fun x => pure (H x)) =
        ProbComp.eval ((saltedSymEncRealLoop sel' a k (liftCTRAdv encReq B) r
          (st.map fun (s, iv, ct) => (s, iv, blockEquiv L m ct))).run
            fun x => pure (curryOracle L m H x))
  | 0, st => by
    unfold saltedCTRRealLoop saltedSymEncRealLoop
    simp only [ProbOracleComp.run_bind, run_liftCTRAdv, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> rfl)
  | r' + 1, st => by
    unfold saltedCTRRealLoop saltedSymEncRealLoop
    simp only [ProbOracleComp.run_bind, run_liftCTRAdv, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr b => rfl
    | inl p =>
      simp only [ProbOracleComp.run_sample, ProbOracleComp.run_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbOracleComp.run_mapM_query, List.map_map, Function.comp_def,
        ProbOracleComp.run_query, pure_bind]
      refine congrArg (PMF.bind (PMF.uniformOfFintype Nonce)) (funext fun iv => ?_)
      have hct : blockEquiv L m (fun i => sel p.1 i +
          ((List.finRange L).map fun j => H (a, k, iv, j)).getD i.val 0) =
          sel' (encReq p.1) + curryOracle L m H (a, k, iv) := by
        have hpad : (fun i : Fin L =>
            sel p.1 i + ((List.finRange L).map fun j => H (a, k, iv, j)).getD i.val 0) =
            sel p.1 + fun j => H (a, k, iv, j) := by
          funext i
          simp [List.getD_eq_getElem?_getD, i.isLt]
        rw [hpad, hsel p.1]
        exact blockEquiv_add (sel p.1) (fun j => H (a, k, iv, j))
      simpa only [Option.map_some, hct] using
        eval_realLoop_eq_symEnc encReq sel sel' hsel B H a k r'
          (some (p.2, (iv, fun i => sel p.1 i +
            ((List.finRange L).map fun j => H (a, k, iv, j)).getD i.val 0)))

private theorem eval_randLoop_eq_symEnc {Salt K Nonce Req Req' State : Type} {L m : ℕ}
    [Fintype Nonce] [Nonempty Nonce] (encReq : Req → Req')
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool))
    (H : Salt × K × Nonce × Fin L → BitString m) (a : Salt) :
    ∀ (r : ℕ) (st : Option (State × Nonce × (Fin L → BitString m))),
      ProbComp.eval ((saltedCTRRandLoop a B r st).run fun x => pure (H x)) =
        ProbComp.eval ((saltedSymEncRandLoop a (liftCTRAdv encReq B) r
          (st.map fun (s, iv, ct) => (s, iv, blockEquiv L m ct))).run
            fun x => pure (curryOracle L m H x))
  | 0, st => by
    unfold saltedCTRRandLoop saltedSymEncRandLoop
    simp only [ProbOracleComp.run_bind, run_liftCTRAdv, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> rfl)
  | r' + 1, st => by
    unfold saltedCTRRandLoop saltedSymEncRandLoop
    simp only [ProbOracleComp.run_bind, run_liftCTRAdv, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr b => rfl
    | inl p =>
      simp only [ProbOracleComp.run_sample, ProbOracleComp.run_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      refine congrArg (PMF.bind (PMF.uniformOfFintype Nonce)) (funext fun iv => ?_)
      rw [← Probability.PMF.uniformOfFintype_map_equiv (blockEquiv L m), PMF.bind_map]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin L → BitString m))) (funext fun ct => ?_)
      simpa only [Function.comp_def, Option.map_some] using
        eval_randLoop_eq_symEnc encReq B H a r' (some (p.2, (iv, ct)))

private theorem bfrom_eq_bind_curry {Salt K Nonce : Type} {L m P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype Nonce] [DecidableEq Nonce]
    (O : BitFixingOracle (Salt × K × Nonce × Fin L) (BitString m) P)
    (e1 : ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) Bool)
    (e2 : ProbOracleComp (fun _ : Salt × K × Nonce => BitString (L * m)) Bool)
    (he : ∀ H, ProbComp.eval (e1.run fun x => pure (H x)) =
      ProbComp.eval (e2.run fun x => pure (curryOracle L m H x))) :
    let badT : Finset (Salt × K × Nonce) := O.fixed.image fun x => (x.1, x.2.1, x.2.2.1)
    let hcard : badT.card ≤ P := Finset.card_image_le.trans O.card_le
    evalAgainstOracle O.toPMF e1 =
      (O.toPMF.map (curryOracle L m)).bind fun v =>
        evalAgainstOracle
          (⟨badT, hcard, v⟩ : BitFixingOracle (Salt × K × Nonce) (BitString (L * m)) P).toPMF
          e2 := by
  intro badT hcard
  have h1 : evalAgainstOracle O.toPMF e1 =
      (O.toPMF.map (curryOracle L m)).bind fun H' =>
        ProbComp.eval (e2.run fun x => pure (H' x)) := by
    simp only [evalAgainstOracle, he, PMF.bind_map, Function.comp_def]
  rw [h1]
  conv_lhs => rw [map_curryOracle_eq_bind_bfo O]
  simp only [PMF.bind_bind, evalAgainstOracle]
  rfl

private noncomputable def liftCTRAIROM {Salt K Nonce Req Req' State : Type} {L m S : ℕ}
    (encReq : Req → Req')
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m))) ((Req × State) ⊕ Bool)) :
    AIROMAdversary (Salt × K × Nonce) (BitString (L * m)) S
      (Salt × Option (State × Nonce × BitString (L * m))) ((Req' × State) ⊕ Bool) where
  preprocess H' := A.preprocess ((curryOracle L m).symm H')
  online σ := liftCTRAdv encReq (A.online σ)

private theorem isQueryBounded_liftCTRAIROM {Salt K Nonce Req Req' State : Type} {L m S T : ℕ}
    (encReq : Req → Req')
    {A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m))) ((Req × State) ⊕ Bool)}
    (hA : A.IsQueryBounded T) :
    (liftCTRAIROM encReq A).IsQueryBounded T :=
  AIROMAdversary.isQueryBounded_of_forall fun σ =>
    isQueryBounded_liftCTRAdv encReq (hA.online_bounded σ)

private theorem airomGame_eq_liftCTRAIROM {Salt K Nonce Req Req' State : Type} {L m S : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype Nonce] [DecidableEq Nonce]
    (encReq : Req → Req')
    (exp : (Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) Bool)
    (exp' : (Salt × Option (State × Nonce × BitString (L * m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce => BitString (L * m)) ((Req' × State) ⊕ Bool)) →
      ProbOracleComp (fun _ : Salt × K × Nonce => BitString (L * m)) Bool)
    (he : ∀ B H, ProbComp.eval ((exp B).run fun x => pure (H x)) =
      ProbComp.eval ((exp' (liftCTRAdv encReq B)).run fun x => pure (curryOracle L m H x)))
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m))) ((Req × State) ⊕ Bool)) :
    airomGame exp A = airomGame exp' (liftCTRAIROM encReq A) := by
  simp only [airomGame, uniformOracle, liftCTRAIROM]
  rw [← Probability.PMF.uniformOfFintype_map_equiv (curryOracle L m), PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun H => by
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using he (A.online (A.preprocess H)) H)

private def encLRPair {L m : ℕ} (p : (Fin L → BitString m) × (Fin L → BitString m)) :
    BitString (L * m) × BitString (L * m) :=
  (blockEquiv L m p.1, blockEquiv L m p.2)

private theorem eval_saltedCTRRealExp_eq {Salt K Nonce State : Type} {L m q : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype Nonce] [Nonempty Nonce]
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m)
        (((Fin L → BitString m) × State) ⊕ Bool))
    (H : Salt × K × Nonce × Fin L → BitString m) :
    ProbComp.eval ((saltedCTRRealExp q B).run fun x => pure (H x)) =
      ProbComp.eval ((saltedSymEncRealExp q (liftCTRAdv (blockEquiv L m) B)).run
        fun x => pure (curryOracle L m H x)) := by
  simp only [saltedCTRRealExp, saltedSymEncRealExp, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun k =>
    eval_realLoop_eq_symEnc (blockEquiv L m) id id (fun _ => rfl) B H a k q none))

private theorem eval_saltedCTRRandExp_eq {Salt K Nonce State : Type} {L m q : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype Nonce] [Nonempty Nonce]
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m)
        (((Fin L → BitString m) × State) ⊕ Bool))
    (H : Salt × K × Nonce × Fin L → BitString m) :
    ProbComp.eval ((saltedCTRRandExp q B).run fun x => pure (H x)) =
      ProbComp.eval ((saltedSymEncRandExp q (liftCTRAdv (blockEquiv L m) B)).run
        fun x => pure (curryOracle L m H x)) := by
  simp only [saltedCTRRandExp, saltedSymEncRandExp, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact congrArg (PMF.bind _) (funext fun a =>
    eval_randLoop_eq_symEnc (blockEquiv L m) B H a q none)

private theorem eval_saltedCTRLRExp_eq {Salt K Nonce State : Type} {L m q : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype Nonce] [Nonempty Nonce]
    (side : Bool)
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m)
        ((((Fin L → BitString m) × (Fin L → BitString m)) × State) ⊕ Bool))
    (H : Salt × K × Nonce × Fin L → BitString m) :
    ProbComp.eval ((saltedCTRLRExp q side B).run fun x => pure (H x)) =
      ProbComp.eval ((saltedSymEncLRExp q side (liftCTRAdv encLRPair B)).run
        fun x => pure (curryOracle L m H x)) := by
  simp only [saltedCTRLRExp, saltedSymEncLRExp, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun k =>
    eval_realLoop_eq_symEnc encLRPair (fun p => if side then p.2 else p.1)
      (fun p => if side then p.2 else p.1) (fun p => by cases side <;> rfl) B H a k q none))

/-! ### Sharp `BF-ROM` and `AI-ROM` Bounds -/

section MainBounds

variable {Salt K Nonce State : Type} {L m : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]

/-- **BF-ROM Salted Multi-Block CTR IND$-CPA Bound.** Valid for all `P, q, T, L, m : Nat`. -/
public theorem bfrom_saltedCTRRealRand_le {P q T : ℕ}
    (O : BitFixingOracle (Salt × K × Nonce × Fin L) (BitString m) P)
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m)
        (((Fin L → BitString m) × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCTRRealExp q) B)
      (bfromGame O (saltedCTRRandExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Nonce : ℝ) := by
  let B' := liftCTRAdv (blockEquiv L m) B
  rw [bfromGame_eq, bfromGame_eq,
    bfrom_eq_bind_curry O (saltedCTRRealExp q B) (saltedSymEncRealExp q B')
      (eval_saltedCTRRealExp_eq B),
    bfrom_eq_bind_curry O (saltedCTRRandExp q B) (saltedSymEncRandExp q B')
      (eval_saltedCTRRandExp_eq B)]
  exact Game.advantage_bind_le _ _ _ fun v =>
    bfrom_saltedSymEncRealRand_le _ B' (isQueryBounded_liftCTRAdv (blockEquiv L m) hB)

/-- **BF-ROM Salted Multi-Block CTR Left-vs-Right IND-CPA Bound.** Valid for all `P, q, T, L, m`.
-/
public theorem bfrom_saltedCTRLR_le {P q T : ℕ}
    (O : BitFixingOracle (Salt × K × Nonce × Fin L) (BitString m) P)
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m)
        ((((Fin L → BitString m) × (Fin L → BitString m)) × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCTRLRExp q false) B)
      (bfromGame O (saltedCTRLRExp q true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Nonce : ℝ) := by
  let B' := liftCTRAdv encLRPair B
  rw [bfromGame_eq, bfromGame_eq,
    bfrom_eq_bind_curry O (saltedCTRLRExp q false B) (saltedSymEncLRExp q false B')
      (eval_saltedCTRLRExp_eq false B),
    bfrom_eq_bind_curry O (saltedCTRLRExp q true B) (saltedSymEncLRExp q true B')
      (eval_saltedCTRLRExp_eq true B)]
  exact Game.advantage_bind_le _ _ _ fun v =>
    bfrom_saltedSymEncLR_le _ B' (isQueryBounded_liftCTRAdv encLRPair hB)

private theorem saltedCTRRealGame_eq {S q : ℕ}
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      (((Fin L → BitString m) × State) ⊕ Bool)) :
    saltedCTRRealGame q A = saltedSymEncRealGame q (liftCTRAIROM (blockEquiv L m) A) :=
  airomGame_eq_liftCTRAIROM (blockEquiv L m) _ _ eval_saltedCTRRealExp_eq A

omit [Nonempty K] in
private theorem saltedCTRRandGame_eq {S q : ℕ}
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      (((Fin L → BitString m) × State) ⊕ Bool)) :
    saltedCTRRandGame q A = saltedSymEncRandGame q (liftCTRAIROM (blockEquiv L m) A) :=
  airomGame_eq_liftCTRAIROM (blockEquiv L m) _ _ eval_saltedCTRRandExp_eq A

private theorem saltedCTRLRGame_eq {S q : ℕ} (side : Bool)
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      ((((Fin L → BitString m) × (Fin L → BitString m)) × State) ⊕ Bool)) :
    saltedCTRLRGame q side A = saltedSymEncLRGame q side (liftCTRAIROM encLRPair A) :=
  airomGame_eq_liftCTRAIROM encLRPair _ _ (eval_saltedCTRLRExp_eq side) A

/-- **AI-ROM Salted Multi-Block CTR IND$-CPA Bound.** -/
public theorem airom_saltedCTRRealRand_le {S q T P : ℕ}
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      (((Fin L → BitString m) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedCTRRealGame q A) (saltedCTRRandGame q A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Nonce : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) := by
  rw [saltedCTRRealGame_eq, saltedCTRRandGame_eq]
  exact airom_saltedSymEncRealRand_le _ (isQueryBounded_liftCTRAIROM (blockEquiv L m) hA) hP hslack

/-- **AI-ROM Salted Multi-Block CTR Left-vs-Right IND-CPA Bound.** -/
public theorem airom_saltedCTRLR_le {S q T P : ℕ}
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      ((((Fin L → BitString m) × (Fin L → BitString m)) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedCTRLRGame q false A) (saltedCTRLRGame q true A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Nonce : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) := by
  rw [saltedCTRLRGame_eq false, saltedCTRLRGame_eq true]
  exact airom_saltedSymEncLR_le _ (isQueryBounded_liftCTRAIROM encLRPair hA) hP hslack

/-- **Balanced Square-Root `AI-ROM` IND$-CPA Bound** for salted `L`-block CTR mode. -/
public theorem airom_saltedCTRRealRand_le_sqrt {S q T : ℕ}
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      (((Fin L → BitString m) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedCTRRealGame q A) (saltedCTRRandGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Nonce : ℝ) + (2 : ℝ) ^ (-slack) := by
  rw [saltedCTRRealGame_eq, saltedCTRRandGame_eq]
  exact airom_saltedSymEncRealRand_le_sqrt _
    (isQueryBounded_liftCTRAIROM (blockEquiv L m) hA) hslack

/-- **Balanced Square-Root `AI-ROM` LR IND-CPA Bound** for salted `L`-block CTR mode. -/
public theorem airom_saltedCTRLR_le_sqrt {S q T : ℕ}
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      ((((Fin L → BitString m) × (Fin L → BitString m)) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedCTRLRGame q false A) (saltedCTRLRGame q true A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + 2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Nonce : ℝ) + (2 : ℝ) ^ (-slack) := by
  rw [saltedCTRLRGame_eq false, saltedCTRLRGame_eq true]
  exact airom_saltedSymEncLR_le_sqrt _ (isQueryBounded_liftCTRAIROM encLRPair hA) hslack

end MainBounds

/-! ### Asymptotic `AI-ROM` Security -/

section Asymptotic

variable {Salt K Nonce State : ℕ → Type} {L m S q T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
  [∀ n, Fintype (Nonce n)] [∀ n, Nonempty (Nonce n)] [∀ n, DecidableEq (Nonce n)]

/-- **Asymptotic `AI-ROM` IND$-CPA Security** for salted multi-block CTR mode. -/
public theorem negligible_airom_saltedCTRRealRand
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hN : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Nonce n))
    (A : ∀ n, AIROMAdversary (Salt n × K n × Nonce n × Fin (L n)) (BitString (m n)) (S n)
      (Salt n × Option (State n × Nonce n × (Fin (L n) → BitString (m n))))
      (((Fin (L n) → BitString (m n)) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedCTRRealGame (q n) (A n))
      (saltedCTRRandGame (q n) (A n))) := by
  simpa only [saltedCTRRealGame_eq, saltedCTRRandGame_eq] using
    negligible_airom_saltedSymEncRealRand (mLen := fun n => L n * m n) hq hT hSK hK hN
      (fun n => liftCTRAIROM (blockEquiv (L n) (m n)) (A n))
      (fun n => isQueryBounded_liftCTRAIROM (blockEquiv (L n) (m n)) (hA n))

/-- **Asymptotic `AI-ROM` Left-vs-Right IND-CPA Security** for salted multi-block CTR mode. -/
public theorem negligible_airom_saltedCTRLR
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hN : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Nonce n))
    (A : ∀ n, AIROMAdversary (Salt n × K n × Nonce n × Fin (L n)) (BitString (m n)) (S n)
      (Salt n × Option (State n × Nonce n × (Fin (L n) → BitString (m n))))
      ((((Fin (L n) → BitString (m n)) × (Fin (L n) → BitString (m n))) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedCTRLRGame (q n) false (A n))
      (saltedCTRLRGame (q n) true (A n))) := by
  simpa only [saltedCTRLRGame_eq] using
    negligible_airom_saltedSymEncLR (mLen := fun n => L n * m n) hq hT hSK hK hN
      (fun n => liftCTRAIROM encLRPair (A n))
      (fun n => isQueryBounded_liftCTRAIROM encLRPair (hA n))

/-! ### Non-Vacuity Witnesses -/

private example {State : ℕ → Type}
    (S q T L : ℕ → ℕ)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hS : ∀ n, S n ≤ 2 ^ n)
    (A : ∀ n, AIROMAdversary (BitString n × BitString n × BitString n × Fin (L n)) (BitString n)
      (S n) (BitString n × Option (State n × BitString n × (Fin (L n) → BitString n)))
      (((Fin (L n) → BitString n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedCTRRealGame (q n) (A n))
      (saltedCTRRandGame (q n) (A n))) := by
  have hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0))) := by
    have hinv : Negligible (fun n => ((2 : ℝ≥0) ^ n)⁻¹) := negligible_inv_two_pow
    refine negligible_of_le hinv fun n => ?_
    have hc : (Fintype.card (BitString n) : ℝ≥0) = (2 : ℝ≥0) ^ n := by simp [BitString]
    rw [hc]
    have hSn : (S n : ℝ≥0) ≤ (2 : ℝ≥0) ^ n := by exact_mod_cast hS n
    calc (S n : ℝ≥0) / ((2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n)
        ≤ (2 : ℝ≥0) ^ n / ((2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n) := by gcongr
      _ = ((2 : ℝ≥0) ^ n)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact negligible_airom_saltedCTRRealRand hq hT hSK
    (.of_forall fun n => by simp [BitString]) (.of_forall fun n => by simp [BitString]) A hA

end Asymptotic

private example :
    let O : BitFixingOracle (BitString 8 × BitString 8 × BitString 6 × Fin 2) (BitString 4) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ _ => false }
    let B (_ : BitString 8 × Option (Unit × BitString 6 × (Fin 2 → BitString 4))) :
        ProbOracleComp (fun _ : BitString 8 × BitString 8 × BitString 6 × Fin 2 => BitString 4)
          (((Fin 2 → BitString 4) × Unit) ⊕ Bool) := pure (Sum.inr false)
    (Game.advantage (bfromGame O (saltedCTRRealExp 0) B)
      (bfromGame O (saltedCTRRandExp 0) B) : ℝ) ≤ 0 := by
  intro O B
  refine (bfrom_saltedCTRRealRand_le (T := 0) O B fun _ => .pure _ 0).trans_eq ?_
  simp

private example :
    let O : BitFixingOracle (BitString 8 × BitString 8 × BitString 6 × Fin 0) (BitString 0) 2 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B (_ : BitString 8 × Option (Unit × BitString 6 × (Fin 0 → BitString 0))) :
        ProbOracleComp (fun _ : BitString 8 × BitString 8 × BitString 6 × Fin 0 => BitString 0)
          ((((Fin 0 → BitString 0) × (Fin 0 → BitString 0)) × Unit) ⊕ Bool) := pure (Sum.inr false)
    (Game.advantage (bfromGame O (saltedCTRLRExp 2 false) B)
      (bfromGame O (saltedCTRLRExp 2 true) B) : ℝ) ≤ 2 / 65536 + 1 / 64 := by
  intro O B
  refine (bfrom_saltedCTRLR_le (T := 0) O B fun _ => .pure _ 0).trans_eq ?_
  simp [BitString]
  norm_num

end Cslib.Crypto.AIROM
