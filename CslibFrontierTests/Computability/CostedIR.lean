/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.Widths
import Cslib.Probability.PMF

/-!
# Tests of `CostedIR` through its public interface

This file is a `module` client with ordinary imports: it sees the public statements and the
exposed definitions of the two `CostedIR` modules, nothing else. Every check is an `example`, and
each example binds the expressions, signatures and interpretations it needs in its own statement.
Where a check does not depend on them, the base sorts, the signature of atomic operations and
its interpretation are arbitrary (the variables `B`, `S`, `O`, `OI`). The examples check:

1. evaluation and the cost annotations of concrete expressions and programs, including the unit
   charge of an atomic operation declared at cost zero, and the bounded scan
   `Comp.consumeFirstM` that marks the first match;
2. the association lists that `Expr.mSet` produces (`mSetVal`): the updated key moves to the
   front, an absent key leaves a full map unchanged, and a map of capacity zero stays empty;
3. the dictionary contract on concrete lists: `MapWellFormed`, `MapEquiv`, and the three laws
   `MapWellFormed.mSetVal`, `mapLookup_mSetVal` and `MapEquiv.mSetVal`, on two lists that differ
   in order and are equivalent as maps;
4. comparators: a comparator that violates `LawfulMapOrd`, and `Expr.MapOrdsValid` on nested
   updates;
5. `Expr.fits_eval_at` on a composite expression whose results are larger than its inputs;
6. `Comp.queries` and `Comp.queriesAt` with weights, after a pure prefix and after a sampler;
7. the exact output distributions of a one-coin and of a two-coin sampler of syntactic weight
   one.
-/

open Cslib Cslib.Computability.CostedIR

variable {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O)

/-! ## 1. Evaluation and cost annotations -/

/-- A conditional over a bounded fold. `Expr.costAt` charges the arm taken (`5` on the first
arm), `Expr.cost` the more expensive arm (`47`). -/
example :
    let e : Expr O [.bool, .nat] .nat :=
      .ite .v0 (.add .v1 (.nat 1)) (.foldrB 10 (.cons .v1 .nil) (.nat 0) (.add .v0 .v1))
    e.eval OI (.cons true (.cons 5 .nil)) = 6 ∧ e.eval OI (.cons false (.cons 5 .nil)) = 5 ∧
      e.costAt OI (.cons true (.cons 5 .nil)) = 5 ∧
      e.costAt OI (.cons false (.cons 5 .nil)) = 47 ∧ e.cost = 47 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Operations declared at cost zero do not form chains of constant cost: every atomic operation
node adds one unit to the declared cost of its operation. -/
example :
    let O₀ : OpSig B :=
      { Op := Unit, dom := fun _ => .nat, cod := fun _ => .nat, cost := fun _ => 0 }
    let e : Expr O₀ [.nat] .nat := Expr.op (O := O₀) () (Expr.op (O := O₀) () (.var .zero))
    e.cost = 3 ∧ ∀ OI₀ : OpsInterp S O₀, e.costAt OI₀ (.cons 7 .nil) = 3 :=
  ⟨rfl, fun _ => rfl⟩

/-- A program over the interface without queries and with the empty sampler signature, so that
its weights are functions on empty types and its query annotation is `0`. A `bind` whose first
part is pure is charged at the branch that its value selects: the specialized cost is `9`, the
static cost `16`. -/
example :
    let I : IfaceSig B := IfaceSig.coinOnly (SampSig.empty B)
    let c : Comp O I [.nat] .nat :=
      .bind (.ret (.eqN .v0 (.nat 0))) (.ite .v0 (.ret (.nat 1)) (.ret (.mulK 64 .v1)))
    c.pureEval? OI (.cons 0 .nil) = some 1 ∧ c.costAt OI (.cons 0 .nil) = 9 ∧ c.cost = 16 ∧
      c.queries (fun g : Empty => nomatch g) (fun s : Empty => nomatch s) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The declared cost of a map node reads the capacity from the type of the map: at every
capacity, a lookup in and an update of the empty map cost the map overhead at that capacity plus
the cost of the subexpressions. At capacity 2 the two overheads are `51` and `141`. -/
example (cap : ℕ) :
    let ord := MapKeyOrd.nat O
    let get : Expr O [] (.opt .nat) := .mapGet ord (.mEmpty (cap := cap)) (.nat 10)
    let set : Expr O [] (.map cap .nat .nat) := .mapSet ord .mEmpty (.nat 10) (.nat 100)
    get.cost = 5 + mapGetOverhead cap 3 3 ∧ set.cost = 12 + mapSetOverhead cap 3 3 ∧
      mapGetOverhead 2 3 3 = 51 ∧ mapSetOverhead 2 3 3 = 141 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The bounded scan `Comp.consumeFirstM`, under every interpretation of the interface. Among the
first three entries the first one above `1` is marked by adding `100`; a later entry that also
satisfies the predicate is left alone, and the fourth entry lies beyond the bound and is
dropped. Without a match the flag is `false` and the entries within the bound are returned
unchanged. -/
example {ι : Type} {T : OracleSpec ι} :
    let I : IfaceSig B := IfaceSig.coinOnly (SampSig.empty B)
    let c : Comp O I [.list .nat] (.prod .bool (.list .nat)) :=
      .consumeFirstM 3 .v0 (.ret (.lt (.nat 1) .v0)) (.add .v0 (.nat 100))
    ∀ II : IfaceInterp S I T,
      c.eval OI II (.cons [1, 2, 3, 4] .nil) = pure (true, [1, 102, 3]) ∧
        c.eval OI II (.cons [1, 0] .nil) = pure (false, [1, 0]) :=
  fun _ => ⟨rfl, rfl⟩

/-! ## 2. The association lists behind `Expr.mSet` -/

/-- Capacity 2. Two distinct keys fit, the later one at the front. A third distinct key leaves
the list unchanged. Updating a present key moves it to the front with its new value. The lookups
agree with the lists, and maps are values: computing the later maps does not change the earlier
ones. -/
example :
    let ord := MapKeyOrd.nat O
    let m₂ : Expr O [] (.map 2 .nat .nat) :=
      .mapSet ord (.mapSet ord .mEmpty (.nat 10) (.nat 100)) (.nat 20) (.nat 200)
    let m₃ : Expr O [] (.map 2 .nat .nat) := .mapSet ord m₂ (.nat 30) (.nat 300)
    let m₄ : Expr O [] (.map 2 .nat .nat) := .mapSet ord m₃ (.nat 10) (.nat 999)
    m₂.eval OI .nil = [(20, 200), (10, 100)] ∧ m₃.eval OI .nil = [(20, 200), (10, 100)] ∧
      m₄.eval OI .nil = [(10, 999), (20, 200)] ∧
      (Expr.mapGet ord m₂ (.nat 10)).eval OI .nil = some 100 ∧
      (Expr.mapGet ord m₂ (.nat 20)).eval OI .nil = some 200 ∧
      (Expr.mapGet ord m₃ (.nat 10)).eval OI .nil = some 100 ∧
      (Expr.mapGet ord m₃ (.nat 20)).eval OI .nil = some 200 ∧
      (Expr.mapGet ord m₃ (.nat 30)).eval OI .nil = none ∧
      (Expr.mapGet ord m₄ (.nat 10)).eval OI .nil = some 999 ∧
      (Expr.mapGet ord m₄ (.nat 20)).eval OI .nil = some 200 ∧
      (Expr.mapGet ord m₄ (.nat 30)).eval OI .nil = none := by
  intro ord m₂ m₃ m₄
  have h₂ : m₂.eval OI .nil = [(20, 200), (10, 100)] := rfl
  have h₃ : m₃.eval OI .nil = [(20, 200), (10, 100)] := by
    simp only [m₃, Expr.mapSet, Expr.eval_mSet, h₂]
    rfl
  have h₄ : m₄.eval OI .nil = [(10, 999), (20, 200)] := by
    simp only [m₄, Expr.mapSet, Expr.eval_mSet, h₃]
    rfl
  refine ⟨h₂, h₃, h₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Expr.mapGet, Expr.eval_mGet, h₂, h₃, h₄]
    rfl

/-- Capacity 0: an update returns the empty list, from an empty and from a nonempty input, and a
lookup returns `none`: after the update, and also in the nonempty input itself, because a lookup
reads at most as many entries as the capacity. -/
example :
    let ord := MapKeyOrd.nat O
    let set : Expr O [.map 0 .nat .nat] (.map 0 .nat .nat) := .mapSet ord .v0 (.nat 1) (.nat 42)
    let getSet : Expr O [.map 0 .nat .nat] (.opt .nat) := .mapGet ord set (.nat 1)
    let get : Expr O [.map 0 .nat .nat] (.opt .nat) := .mapGet ord .v0 (.nat 1)
    set.eval OI (.cons [] .nil) = [] ∧ set.eval OI (.cons [(1, 5), (2, 6)] .nil) = [] ∧
      getSet.eval OI (.cons [] .nil) = none ∧
      getSet.eval OI (.cons [(1, 5), (2, 6)] .nil) = none ∧
      get.eval OI (.cons [(1, 5), (2, 6)] .nil) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. The dictionary contract: `MapWellFormed`, `MapEquiv` and the three laws -/

/-- Setting key `10` to `100` in `[(20, 200), (10, 100)]` gives `[(10, 100), (20, 200)]`. The two
lists differ, both are well-formed, and they are equivalent as maps, by `mapLookup_mSetVal`. By
`MapWellFormed.mSetVal` an update of the first list is well-formed. By `MapEquiv.mSetVal` the two
lists have equally many entries and a further update of both gives equivalent maps, although the
two results are again different lists. -/
example :
    let eqE := (MapKeyOrd.nat O).eqE
    let l₁ : List (ℕ × ℕ) := [(20, 200), (10, 100)]
    let l₂ : List (ℕ × ℕ) := [(10, 100), (20, 200)]
    mSetVal (v := .nat) OI 2 eqE l₁ 10 100 = l₂ ∧ l₁ ≠ l₂ ∧
      MapWellFormed (v := .nat) OI 2 eqE l₁ ∧ MapWellFormed (v := .nat) OI 2 eqE l₂ ∧
      MapEquiv (v := .nat) OI eqE l₁ l₂ ∧
      MapWellFormed (v := .nat) OI 2 eqE (mSetVal OI 2 eqE l₁ 20 7) ∧
      (l₁.length = l₂.length ∧
        MapEquiv (v := .nat) OI eqE (mSetVal OI 2 eqE l₁ 30 300) (mSetVal OI 2 eqE l₂ 30 300)) ∧
      mSetVal (v := .nat) OI 2 eqE l₁ 30 300 ≠ mSetVal (v := .nat) OI 2 eqE l₂ 30 300 := by
  intro eqE l₁ l₂
  have hord : LawfulMapOrd OI eqE (MapKeyOrd.nat O).ltE := LawfulMapOrd.nat OI
  have hne : [(20, 200), (10, 100)] ≠ [(10, 100), (20, 200)] := by decide
  have h₁ : MapWellFormed (v := .nat) OI 2 eqE l₁ := ⟨Nat.le_refl 2, List.pairwise_pair.2 rfl⟩
  have h₂ : MapWellFormed (v := .nat) OI 2 eqE l₂ := ⟨Nat.le_refl 2, List.pairwise_pair.2 rfl⟩
  have h : MapEquiv (v := .nat) OI eqE l₁ l₂ := fun x => by
    have hx := mapLookup_mSetVal hord h₁ 10 100 x
    cases hc : eqE.eval OI (.cons x (.cons 10 .nil))
    · rw [hc] at hx
      exact hx.symm
    · rw [hc] at hx
      exact (mapLookup_congr (v := .nat) hord hc l₁).trans hx.symm
  exact ⟨rfl, hne, h₁, h₂, h, h₁.mSetVal hord 20 7, h.mSetVal hord h₁ h₂ 30 300, hne⟩

/-! ## 4. Comparators: `LawfulMapOrd` and `Expr.MapOrdsValid` -/

/-- A constantly true strict order fails `LawfulMapOrd`: it is not irreflexive. -/
example : ¬ LawfulMapOrd OI (.eqN .v0 .v1) (.bool true) := by
  intro h
  have hIrrefl := h.lt_irrefl 0
  simp [Expr.eval] at hIrrefl

/-- `Expr.MapOrdsValid` on four nested updates: the comparator of every `.mSet` node is
certified, each occurrence separately. -/
example :
    let ord := MapKeyOrd.nat O
    let m₂ : Expr O [] (.map 2 .nat .nat) :=
      .mapSet ord (.mapSet ord .mEmpty (.nat 10) (.nat 100)) (.nat 20) (.nat 200)
    let m₄ : Expr O [] (.map 2 .nat .nat) :=
      .mapSet ord (.mapSet ord m₂ (.nat 30) (.nat 300)) (.nat 10) (.nat 999)
    m₄.MapOrdsValid OI := by
  intro ord m₂ m₄
  have hOrd : LawfulMapOrd OI ord.eqE ord.ltE := LawfulMapOrd.nat OI
  have step (m : Expr O [] (.map 2 .nat .nat)) (a b : ℕ) (hm : m.MapOrdsValid OI) :
      (Expr.mapSet ord m (.nat a) (.nat b)).MapOrdsValid OI :=
    ⟨hOrd, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, hm, trivial, trivial⟩
  exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ trivial)))

/-! ## 5. `Expr.fits_eval_at` on a composite expression whose results grow -/

/-- One base sort carried by `ℕ` and measured by bit length, with a successor operation of
declared cost one, which is size-honest. The inputs `7` and `5` have bit length 3, so the
environment fits at `3`; the result fits at `3` plus its specialized cost by
`Expr.fits_eval_at`, and the growth is real: neither `15` nor `8` fits at `3`. -/
example :
    let S₀ : SortInterp Unit := { den := fun _ => ℕ, words := fun _ => RAM.bitLength }
    let O₀ : OpSig Unit :=
      { Op := Unit, dom := fun _ => .base (), cod := fun _ => .base (), cost := fun _ => 1 }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun _ (x : ℕ) => (x + 1 : ℕ) }
    let t : Ty Unit := .prod (.list .nat) (.map 2 .nat (.base ()))
    let e : Expr O₀ [.base (), .nat] t :=
      .pair (.cons (.mulK 3 .v1) (.cons (.add .v1 (.nat 0)) .nil))
        (.mapSet (MapKeyOrd.nat O₀) .mEmpty .v1 (Expr.op (O := O₀) () .v0))
    let ρ : Env S₀ [.base (), .nat] := .cons (7 : ℕ) (.cons (5 : ℕ) .nil)
    let r : List ℕ × List (ℕ × ℕ) := ([15, 5], [(5, 8)])
    OI₀.SizeHonest ∧ e.eval OI₀ ρ = r ∧ Env.Fits S₀ 3 ρ ∧
      t.Fits S₀ (3 + e.costAt OI₀ ρ) r ∧ ¬ (Ty.list .nat).Fits S₀ 3 r.1 ∧
      ¬ (Ty.map 2 .nat (.base ())).Fits S₀ 3 r.2 := by
  intro S₀ O₀ OI₀ t e ρ r
  have hO : OI₀.SizeHonest := fun _ (x : ℕ) W (hx : RAM.bitLength x ≤ W) => by
    change RAM.bitLength (x + 1) ≤ W + 1
    have hAdd := bitLength_add_le_max x 1
    have hPos := RAM.one_le_bitLength x
    have hOne : RAM.bitLength 1 = 1 := by decide
    omega
  have hρ : Env.Fits S₀ 3 ρ :=
    ⟨(by decide : RAM.bitLength 7 ≤ 3), (by decide : RAM.bitLength 5 ≤ 3), trivial⟩
  refine ⟨hO, rfl, hρ, Expr.fits_eval_at hO e 3 ρ hρ, fun h => ?_, fun h => ?_⟩
  · exact (by decide : ¬ RAM.bitLength 15 ≤ 3) (h.2 15 (by simp [r]))
  · exact (by decide : ¬ RAM.bitLength 8 ≤ 3) (h.2 (5, (8 : ℕ)) (by simp [r])).2

/-! ## 6. Weighted `Comp.queries` and `Comp.queriesAt` -/

/-- With weight `5` per query and `3` per sampler. After a pure prefix the continuation is
specialized to the branch taken, which makes no query: `0` against the static `5`. After a
sampler the same continuation keeps its static weight: `3 + 5` in both annotations. -/
example :
    let I : IfaceSig B :=
      { Tag := Unit, dom := fun _ => .nat, cod := fun _ => .nat, qCost := fun _ => 0,
        smp := { Samp := Unit, sDom := fun _ => .unit, sTy := fun _ => .bool,
                 sCost := fun _ => 1 } }
    let k : Comp O I [.bool] .nat := .ite .v0 (Comp.query (I := I) () (.nat 1)) (.ret (.nat 0))
    let afterPure : Comp O I [] .nat := .bind (.ret (.bool false)) k
    let afterSample : Comp O I [] .nat := .bind (Comp.sample (I := I) () .unit) k
    afterPure.queries (fun _ => 5) (fun _ => 3) = 5 ∧
      afterPure.queriesAt OI (fun _ => 5) (fun _ => 3) .nil = 0 ∧
      afterSample.queries (fun _ => 5) (fun _ => 3) = 8 ∧
      afterSample.queriesAt OI (fun _ => 5) (fun _ => 3) .nil = 8 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 7. Exact distributions: a syntactic weight is not a number of coin draws -/

/-- A sampler of syntactic weight one that draws one fair coin: the outputs `10` and `20` have
probability `1 / 2` each, and no other output occurs. -/
example :
    let X : SampSig B :=
      { Samp := Unit, sDom := fun _ => .unit, sTy := fun _ => .bool, sCost := fun _ => 1 }
    let SI : SampInterp S X :=
      { samp := fun _ _ => ProbComp.unifFin 1 >>= fun b => pure (b.val == 1) }
    let c : Comp O (IfaceSig.coinOnly X) [] .nat :=
      .bind (Comp.sample (I := IfaceSig.coinOnly X) () .unit)
        (.ite .v0 (.ret (.nat 10)) (.ret (.nat 20)))
    let p := ProbComp.eval (c.eval OI (IfaceInterp.coinOnly SI) .nil)
    c.queries (fun _ => 1) (fun _ => 1) = 1 ∧
      (∀ n, p n = (if n = 20 then (1 : ENNReal) / 2 else 0) + (if n = 10 then 1 / 2 else 0)) ∧
      p 10 = 1 / 2 ∧ p 20 = 1 / 2 ∧ p 0 = 0 := by
  intro X SI c p
  have hp (n : ℕ) :
      p n = (if n = 20 then (1 : ENNReal) / 2 else 0) + (if n = 10 then 1 / 2 else 0) := by
    have hEq : c.eval OI (IfaceInterp.coinOnly SI) .nil =
        OracleComp.interpret ProbComp.unifFin
            (ProbComp.unifFin 1 >>= fun b => pure (b.val == 1)) >>=
          fun x => if x = true then pure (10 : ℕ) else pure 20 := rfl
    change ProbComp.eval (c.eval OI (IfaceInterp.coinOnly SI) .nil) n = _
    rw [hEq, ProbComp.interpret_unifFin, ProbComp.eval_bind, ProbComp.eval_bind,
      ProbComp.eval_unifFin, PMF.bind_bind]
    simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply, tsum_fintype,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true, ProbComp.eval_pure, PMF.pure_apply, mul_ite, mul_one,
      mul_zero, one_div, Nat.cast_add, Nat.cast_one]
    norm_num
  refine ⟨rfl, hp, ?_, ?_, ?_⟩
  all_goals
    rw [hp]
    norm_num

/-- A sampler of the same syntactic weight one that draws two fair coins and returns their sum.
Each of the four pairs of coin values has probability `1 / 2 * (1 / 2)`: the outputs `0` and `2`
arise from one pair each, the output `1` from two pairs, and no other output occurs. The sampler
weight of `Comp.queries` is therefore not a count of coin draws. -/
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
      (∀ n, p n = (1 : ENNReal) / 2 *
            (1 / 2 * (if n = 0 then 1 else 0) + 1 / 2 * (if n = 1 then 1 else 0)) +
          1 / 2 * (1 / 2 * (if n = 1 then 1 else 0) + 1 / 2 * (if n = 2 then 1 else 0))) ∧
      p 0 = 1 / 2 * (1 / 2) ∧ p 1 = 1 / 2 * (1 / 2) + 1 / 2 * (1 / 2) ∧
      p 2 = 1 / 2 * (1 / 2) ∧ p 3 = 0 := by
  intro X SI c p
  have hp (n : ℕ) : p n = (1 : ENNReal) / 2 *
        (1 / 2 * (if n = 0 then 1 else 0) + 1 / 2 * (if n = 1 then 1 else 0)) +
      1 / 2 * (1 / 2 * (if n = 1 then 1 else 0) + 1 / 2 * (if n = 2 then 1 else 0)) := by
    have hEq : c.eval OI (IfaceInterp.coinOnly SI) .nil =
        OracleComp.interpret ProbComp.unifFin
          (ProbComp.unifFin 1 >>= fun a => ProbComp.unifFin 1 >>= fun b => pure (a.val + b.val)) :=
      rfl
    change ProbComp.eval (c.eval OI (IfaceInterp.coinOnly SI) .nil) n = _
    rw [hEq, ProbComp.interpret_unifFin]
    simp only [ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure, PMF.bind_apply,
      tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
      Fin.sum_univ_succ, Fin.sum_univ_zero, PMF.pure_apply]
    norm_num
  refine ⟨rfl, hp, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hp]
    norm_num
