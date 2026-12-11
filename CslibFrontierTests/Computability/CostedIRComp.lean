/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.Comp
import Cslib.Probability.PMF

/-!
# Tests of `CostedIR.Comp` through its public interface

This file is a `module` client with ordinary imports: every check is an `example` (zero public
declarations). The examples verify:

1. pure-prefix specialization (`Comp.pureEval?`, `Comp.pureEval?_sound`, `Comp.costAt`,
   `Comp.cost`) on a `bind` over `IfaceSig.coinOnly (SampSig.empty B)`;
2. `Comp.consumeFirstM` early-stop marking and clamping;
3. concrete evaluation of `iter`, `findM`, `anyM`, `mapM`, `foldM`, `caseOpt`, and `caseSum`,
   together with `Comp.exists_eval_eq_pure_coinOnly_empty` on a loop where `Comp.pureEval?`
   returns `none`;
4. semantic query-budget soundness (`Comp.isCostBounded_eval`) and result-size soundness
   (`Comp.fits_eval_at`) on a non-trivial `.nat`-returning sampler, an external query, pure vs.
   sampler prefixes, and an `iter` loop (`Comp.queriesAt` multiplied by iteration count);
5. result-size soundness when a scan predicate performs runtime-bounded iteration;
6. exact `PMF` distribution of a two-coin sampler of syntactic weight one via `Comp.eval`,
   `IfaceInterp.coinOnly`, and `ProbComp.interpret_unifFin`.
-/

open Cslib Cslib.Computability.CostedIR

variable {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O)

/-- A pure-prefix `bind`: `Comp.pureEval?` returns `some 1`, `Comp.pureEval?_sound` certifies
`c.eval = pure 1`, and `Comp.costAt` charges only the taken branch (`9` vs. static `16`). -/
example {ι : Type} {T : OracleSpec ι}
    (II : IfaceInterp S (IfaceSig.coinOnly (SampSig.empty B)) T) :
    let I : IfaceSig B := IfaceSig.coinOnly (SampSig.empty B)
    let c : Comp O I [.nat] .nat :=
      .bind (.ret (.eqN .v0 (.nat 0))) (.ite .v0 (.ret (.nat 1)) (.ret (.mulK 64 .v1)))
    c.pureEval? OI (.cons 0 .nil) = some 1 ∧
      c.eval OI II (.cons 0 .nil) = pure 1 ∧
      c.costAt OI (.cons 0 .nil) = 9 ∧ c.cost = 16 := by
  intro I c
  have hp : c.pureEval? OI (.cons 0 .nil) = some 1 := rfl
  exact ⟨hp, c.pureEval?_sound OI II _ hp, rfl, rfl⟩

/-- `Comp.consumeFirstM` marks only the first matching element within the clamp bound `3` and
leaves non-matching lists unchanged. -/
example {ι : Type} {T : OracleSpec ι} :
    let I : IfaceSig B := IfaceSig.coinOnly (SampSig.empty B)
    let c : Comp O I [.list .nat] (.prod .bool (.list .nat)) :=
      .consumeFirstM 3 .v0 (.ret (.lt (.nat 1) .v0)) (.add .v0 (.nat 100))
    ∀ II : IfaceInterp S I T,
      c.eval OI II (.cons [1, 2, 3, 4] .nil) = pure (true, [1, 102, 3]) ∧
        c.eval OI II (.cons [1, 0] .nil) = pure (false, [1, 0]) :=
  fun _ => ⟨rfl, rfl⟩

/-- Concrete evaluation of `iter`, `findM`, `anyM`, `mapM`, `foldM`, `caseOpt`, and `caseSum`,
plus `Comp.exists_eval_eq_pure_coinOnly_empty` on an `iter` loop where `Comp.pureEval? = none`. -/
example {ι : Type} {T : OracleSpec ι}
    (II : IfaceInterp S (IfaceSig.coinOnly (SampSig.empty B)) T) :
    let I : IfaceSig B := IfaceSig.coinOnly (SampSig.empty B)
    let cIter : Comp O I [.nat] .nat := .iter 3 .v0 (.ret (.add .v0 (.nat 2)))
    let cFind : Comp O I [.list .nat] (.opt .nat) := .findM 3 .v0 (.ret (.lt (.nat 4) .v0))
    let cAny : Comp O I [.list .nat] .bool := .anyM 3 .v0 (.ret (.eqN .v0 (.nat 5)))
    let cMap : Comp O I [.list .nat] (.list .nat) := .mapM 2 .v0 (.ret (.add .v0 (.nat 10)))
    let cFold : Comp O I [.list .nat] .nat := .foldM 3 .v0 (.nat 0) (.ret (.add .v0 .v1))
    let cOpt : Comp O I [.opt .nat] .nat := .caseOpt .v0 (.ret (.nat 99)) (.ret (.add .v0 (.nat 1)))
    let cSum : Comp O I [.sum .nat .nat] .nat :=
      .caseSum .v0 (.ret (.add .v0 (.nat 1))) (.ret (.add .v0 (.nat 10)))
    cIter.pureEval? OI (.cons 1 .nil) = none ∧
      (∃ v, cIter.eval OI II (.cons 1 .nil) = pure v) ∧
      cIter.eval OI II (.cons 1 .nil) = pure 7 ∧
      cFind.eval OI II (.cons [2, 5, 9, 10] .nil) = pure (some 5) ∧
      cAny.eval OI II (.cons [2, 5, 9] .nil) = pure true ∧
      cMap.eval OI II (.cons [1, 2, 3] .nil) = pure [11, 12] ∧
      cFold.eval OI II (.cons [2, 3, 4, 100] .nil) = pure 9 ∧
      cOpt.eval OI II (.cons (some 4) .nil) = pure 5 ∧
      cSum.eval OI II (.cons (.inr 7) .nil) = pure 17 := by
  intro I cIter cFind cAny cMap cFold cOpt cSum
  refine ⟨rfl, cIter.exists_eval_eq_pure_coinOnly_empty OI II _, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [cFind, Comp.eval, Expr.eval, Expr.v0, Env.get,
      List.findM?_eq_findSomeM?, List.findSomeM?_cons]
  · simp [cAny, Comp.eval, Expr.eval, Expr.v0, Env.get]
  · simp [cMap, Comp.eval, Expr.eval, Expr.v0, Env.get]
  · simp [cFold, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Env.get]

/-- Semantic query-budget soundness (`Comp.isCostBounded_eval`) and result-size soundness
(`Comp.fits_eval_at`) with a non-trivial `.nat`-returning sampler (`sCost = 2`), an external query
(`qCost = 2`), pure vs. sampler prefixes, and a 3-step `iter` loop (`queriesAt = 3 * 5 = 15`). -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O₀ : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
    let I : IfaceSig Empty :=
      { Tag := Unit, dom := fun _ => .nat, cod := fun _ => .nat, qCost := fun _ => 2,
        smp := { Samp := Unit, sDom := fun _ => .unit, sTy := fun _ => .nat,
                 sCost := fun _ => 2 } }
    let II : IfaceInterp S₀ I unifSpec :=
      { fwdU := ProbComp.unifFin
        enc := fun _ _ => 3
        dec := fun _ _ r => r.val
        smp := { samp := fun _ _ => ProbComp.unifFin 3 >>= fun r => pure r.val } }
    let k : Comp O₀ I [.nat] .nat :=
      .ite (.eqN .v0 (.nat 0)) (.ret (.nat 0)) (Comp.query (I := I) () .v0)
    let afterPure : Comp O₀ I [] .nat := .bind (.ret (.nat 0)) k
    let afterSample : Comp O₀ I [] .nat := .bind (Comp.sample (I := I) () .unit) k
    let loopQ : Comp O₀ I [.nat] .nat := .iter 3 .v0 (Comp.query (I := I) () .v0)
    afterPure.queries (fun _ => 5) (fun _ => 3) = 5 ∧
      afterPure.queriesAt OI₀ (fun _ => 5) (fun _ => 3) .nil = 0 ∧
      loopQ.queriesAt OI₀ (fun _ => 5) (fun _ => 3) (.cons 1 .nil) = 15 ∧
      OracleComp.IsCostBounded (fun _ => 1) (afterPure.eval OI₀ II .nil) 0 ∧
      OracleComp.IsCostBounded (fun _ => 1) (afterSample.eval OI₀ II .nil) 8 ∧
      OracleComp.IsCostBounded (fun _ => 1) (loopQ.eval OI₀ II (.cons 1 .nil)) 15 ∧
      ∀ y ∈ (afterSample.eval OI₀ II .nil).support,
        (Ty.nat).Fits S₀ (1 + afterSample.costAt OI₀ .nil) y := by
  intro S₀ O₀ OI₀ I II k afterPure afterSample loopQ
  have hO : OI₀.SizeHonest := fun o => o.elim
  have hBit : ∀ r : Fin 4, RAM.bitLength r.val ≤ 2 := fun r => by
    have hlt : r.val < 4 := r.isLt
    have : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have hI : II.SizeHonest := ⟨fun _ _ W _ y hy => by
    obtain ⟨r, -, hr⟩ := OracleComp.mem_supportWith_bind_iff.1 hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hr
    have := hBit r; change RAM.bitLength r.val ≤ W + 2; omega,
    fun _ _ W _ r => by have := hBit r; change RAM.bitLength r.val ≤ W + 2; omega⟩
  have hs : ∀ (s : Unit) (x : Unit),
      OracleComp.IsCostBounded (fun _ => 1)
        (OracleComp.interpret II.fwdU (II.smp.samp s x)) 3 := fun _ _ => by
    rw [ProbComp.interpret_unifFin]
    exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) 3).bind
      fun _ => .pure _ 0).mono (by omega)
  have hPure := afterPure.isCostBounded_eval OI₀ II (fun _ => 1) (fun _ => 5) (fun _ => 3)
    (fun _ _ => by omega) hs .nil
  have hSamp := afterSample.isCostBounded_eval OI₀ II (fun _ => 1) (fun _ => 5) (fun _ => 3)
    (fun _ _ => by omega) hs .nil
  have hLoop := loopQ.isCostBounded_eval OI₀ II (fun _ => 1) (fun _ => 5) (fun _ => 3)
    (fun _ _ => by omega) hs (.cons 1 .nil)
  have hBodies : afterSample.HasStaticBodies := by
    simp [afterSample, k, Comp.HasStaticBodies, Comp.IsStatic, Expr.IsStatic, Expr.v0]
  exact ⟨rfl, rfl, rfl, hPure, hSamp, hLoop,
    Comp.fits_eval_at hO hI afterSample hBodies 1 .nil trivial⟩

/-- A scan predicate can use runtime-bounded iteration even in a bind continuation.
The result-size bound for marking the first matching entry uses the static mark expression. -/
example {ι : Type} {T : OracleSpec ι}
    (II : IfaceInterp S (IfaceSig.coinOnly (SampSig.empty B)) T)
    (hO : OI.SizeHonest) (hI : II.SizeHonest) :
    let I := IfaceSig.coinOnly (SampSig.empty B)
    let p : Comp O I [.nat] .bool :=
      .bind (.ret .unit) (.ret (.whileB .v1 (.bool true) (.some .v0)))
    let xs : Expr O [] (.list .nat) := .cons (.nat 1) .nil
    let find : Comp O I [] (.opt .nat) := .findM 1 xs p
    let any : Comp O I [] .bool := .anyM 1 xs p
    let mark : Comp O I [] (.prod .bool (.list .nat)) :=
      .consumeFirstM 1 xs p (.add .v0 (.nat 1))
    ¬ p.HasStaticBodies ∧ find.HasStaticBodies ∧ any.HasStaticBodies ∧
      mark.eval OI II .nil = pure (true, [2]) ∧
      ∀ y ∈ (mark.eval OI II .nil).support,
        (Ty.prod .bool (.list .nat)).Fits S (mark.costAt OI .nil) y := by
  intro I p xs find any mark
  refine ⟨by simp [p, Comp.HasStaticBodies, Comp.IsStatic, Expr.IsStatic],
    trivial, trivial, rfl, ?_⟩
  exact mark.fits_eval_at hO hI (by refine ⟨trivial, trivial⟩) 0 .nil trivial

/-- Under `IfaceInterp.coinOnly`, a two-coin sampler of syntactic weight `1` evaluates via
`Comp.eval` and `ProbComp.interpret_unifFin` to a `1/4, 1/2, 1/4` distribution on `{0, 1, 2}`. -/
example :
    let X : SampSig B :=
      { Samp := Unit, sDom := fun _ => .unit, sTy := fun _ => .nat, sCost := fun _ => 1 }
    let SI : SampInterp S X :=
      { samp := fun _ _ =>
          ProbComp.unifFin 1 >>= fun a => ProbComp.unifFin 1 >>= fun b => pure (a.val + b.val) }
    let c : Comp O (IfaceSig.coinOnly X) [] .nat :=
      Comp.sample (I := IfaceSig.coinOnly X) () .unit
    let p := ProbComp.eval (c.eval OI (IfaceInterp.coinOnly SI) .nil)
    c.queries (fun _ => 1) (fun _ => 1) = 1 ∧
      p 0 = 1 / 2 * (1 / 2) ∧ p 1 = 1 / 2 * (1 / 2) + 1 / 2 * (1 / 2) ∧
      p 2 = 1 / 2 * (1 / 2) ∧ p 3 = 0 := by
  intro X SI c p
  have hp (n : ℕ) : p n = (1 : ENNReal) / 2 *
        (1 / 2 * (if n = 0 then 1 else 0) + 1 / 2 * (if n = 1 then 1 else 0)) +
      1 / 2 * (1 / 2 * (if n = 1 then 1 else 0) + 1 / 2 * (if n = 2 then 1 else 0)) := by
    change ProbComp.eval (OracleComp.interpret ProbComp.unifFin
      (ProbComp.unifFin 1 >>= fun a => ProbComp.unifFin 1 >>= fun b => pure (a.val + b.val))) n = _
    rw [ProbComp.interpret_unifFin]
    simp only [ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure, PMF.bind_apply,
      tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
      Fin.sum_univ_succ, Fin.sum_univ_zero, PMF.pure_apply]
    norm_num
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  all_goals (rw [hp]; norm_num)
