/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Extractor
public import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Constructive 1-Round `Q`-Query Classical-ROM Extractor: Definitions & Soundness

Defines the answer-tape gluing operation `romGlue`, conditioned tail permutations `TailPerm`,
named-query acceptance `namedAccept`, rewound single-challenge oracle `romSub`, and constructive
1-round `Q`-query classical-ROM tree extractor `romTreeExtract1`, together with soundness
(`romTreeExtract1_sound`), hard per-execution run ceiling (`romTreeExtract1_cost_le`), run-count
summability (`romTreeExtract1_runs_summable`), and presampling coupling to `detExtract`
(`bind_branchStep_eq_detExtract`) (step toward #12979 / `[AFK2022]`, locator not verified).

**Model scope:** `romTreeExtract1` operates in `Cslib.OracleComp.runWithAnswers`'s Bellare–Neven
fresh-answer-tape model (distinct-query tapes padded by `default` past `Q`). A consistent
memoized lazy-RO wrapper with unqueried verifier-query padding (`Q → Q + 1`) layers on top of
this base extractor.

## Main definitions

* `Cslib.Crypto.Protocols.TreeSpecialSound.romGlue`, `.TailPerm`: answer-tape gluing at index `j`
  and permutations with a fixed initial element.
* `Cslib.Crypto.Protocols.TreeSpecialSound.RomExtractedWitness`, `.RomRunTrace`, `.romRunTrace`:
  extracted `k`-transcript witness bundle and deterministic execution trace on a presampled tape.
* `Cslib.Crypto.Protocols.TreeSpecialSound.namedAccept`, `.romNamedAcceptProb`, `.romSub`,
  `.romScanTail`, `.romTreeExtract1`, `.branchStep`: named-query acceptance, rewinding subroutine,
  and constructive `Q`-query classical-ROM tree extractor.

## Main results

* `Cslib.Crypto.Protocols.TreeSpecialSound.bind_romGlue`, `.uniform_tailPerm_bind`,
  `.bind_branchStep_eq_detExtract`: uniform-tape gluing, conditional permutation, and presampling
  coupling laws.
* `Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1_sound`: every extracted witness has
  supported coins, injective challenges, and accepting executions sharing `w.query` at `w.index`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1_zero_cost_eq`,
  `.romTreeExtract1_cost_le`, `.romTreeExtract1_runs_summable`: hard `1 ≤ cost ≤ |H|` bounds
  and run-count summability.

## References

* [T. Attema, S. Fehr, M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive Proofs*]
  [AFK2022] (CRYPTO 2022, locator not verified).
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006] (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

open Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ## 1. Tape Gluing (`romGlue`) and Conditioned Permutations (`TailPerm`) -/

/-- Glues prefix answers `b` strictly before `j`, answer `t` at `j`, and suffix answers `r`
strictly after `j`. -/
@[expose] def romGlue {H : Type} {Q : ℕ} (j : Fin Q) (b : Fin Q → H) (t : H)
    (r : Fin Q → H) : Fin Q → H :=
  fun i => if i < j then b i else if i = j then t else r i

/-- Evaluating `romGlue` at the glued index `j` returns `t`. -/
theorem romGlue_self {H : Type} {Q : ℕ} (j : Fin Q) (b : Fin Q → H) (t : H) (r : Fin Q → H) :
    romGlue j b t r j = t := by
  simp only [romGlue, lt_self_iff_false, ↓reduceIte]

/-- Gluing again at the same index `j` overwrites the suffix from `j` on while preserving `b`
strictly before `j`. -/
theorem romGlue_romGlue {H : Type} {Q : ℕ} (j : Fin Q) (b : Fin Q → H) (t : H) (r : Fin Q → H)
    (c : H) (r' : Fin Q → H) :
    romGlue j (romGlue j b t r) c r' = romGlue j b c r' := by
  funext i
  by_cases hi : i < j <;> simp only [romGlue, hi, ↓reduceIte]

private theorem romGlue_take {H : Type} {Q : ℕ} (j : Fin Q) (b : Fin Q → H) (t : H)
    (r : Fin Q → H) :
    (List.ofFn (romGlue j b t r)).take j.val = (List.ofFn b).take j.val := by
  refine List.ext_getElem (by simp only [List.length_take, List.length_ofFn]) fun i hi _ => ?_
  simp only [List.length_take, List.length_ofFn] at hi
  have hlt : (⟨i, by omega⟩ : Fin Q) < j := Fin.lt_def.mpr (Nat.lt_min.mp hi).1
  simp only [List.getElem_take, List.getElem_ofFn, romGlue, hlt, ↓reduceIte]

private def romGlueEquiv {H : Type} {Q : ℕ} (j : Fin Q) :
    ((Fin Q → H) × (H × (Fin Q → H))) ≃ ((Fin Q → H) × ((Fin Q → H) × H)) where
  toFun
    | (b, t, r) => (romGlue j b t r, (fun i => if i < j then r i else b i, r j))
  invFun
    | (g, c, rj) =>
      (fun i => if i < j then g i else c i, g j,
        fun i => if i < j then c i else if i = j then rj else g i)
  left_inv
    | (b, t, r) => by
      refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (funext fun i => ?_))
      · by_cases hi : i < j <;> simp only [romGlue, hi, ↓reduceIte]
      · simp only [romGlue, lt_self_iff_false, ↓reduceIte]
      · rcases lt_trichotomy i j with hi | rfl | hi
        · simp only [hi, ↓reduceIte]
        · simp only [lt_self_iff_false, ↓reduceIte]
        · simp only [hi.not_gt, hi.ne', romGlue, ↓reduceIte]
  right_inv
    | (g, c, rj) => by
      refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
      · rcases lt_trichotomy i j with hi | rfl | hi
        · simp only [romGlue, hi, ↓reduceIte]
        · simp only [romGlue, lt_self_iff_false, ↓reduceIte]
        · simp only [romGlue, hi.not_gt, hi.ne', ↓reduceIte]
      · by_cases hi : i < j <;> simp only [hi, ↓reduceIte]
      · simp only [lt_self_iff_false, ↓reduceIte]

/-- Sampling `b`, `t`, and `r` independently uniformly and forming `romGlue j b t r` yields a
single uniformly random vector `Fin Q → H`. -/
theorem bind_romGlue {H γ : Type} [Fintype H] [Nonempty H] {Q : ℕ}
    (j : Fin Q) (k : (Fin Q → H) → PMF γ) :
    ((PMF.uniformOfFintype (Fin Q → H)).bind fun b =>
      (PMF.uniformOfFintype H).bind fun t =>
        (PMF.uniformOfFintype (Fin Q → H)).bind fun r => k (romGlue j b t r)) =
      (PMF.uniformOfFintype (Fin Q → H)).bind k := by
  have hProd : ((PMF.uniformOfFintype (Fin Q → H)).bind fun b =>
      (PMF.uniformOfFintype H).bind fun t =>
        (PMF.uniformOfFintype (Fin Q → H)).bind fun r => k (romGlue j b t r)) =
      (PMF.uniformOfFintype (Fin Q → H)).bind fun b =>
        (PMF.uniformOfFintype (H × (Fin Q → H))).bind fun tr =>
          k (romGlueEquiv j (b, tr)).1 := by
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
    rfl
  rw [hProd]
  exact Probability.PMF.uniformOfFintype_bind_bind_fst_equiv (romGlueEquiv j) k

/-- Bijections `Fin |H| ≃ H` sending index `0` to a fixed initial element `c₀`. -/
abbrev TailPerm (H : Type) [Fintype H] [Nonempty H] (c₀ : H) : Type :=
  {π : Fin (Fintype.card H) ≃ H // π ⟨0, Fintype.card_pos⟩ = c₀}

instance {H : Type} [Fintype H] [Nonempty H] (c₀ : H) : Nonempty (TailPerm H c₀) := by
  classical
  let π₀ := (Fintype.equivFin H).symm
  refine ⟨⟨π₀.trans (Equiv.swap (π₀ ⟨0, Fintype.card_pos⟩) c₀), ?_⟩⟩
  simp only [Equiv.trans_apply, Equiv.swap_apply_left]

private theorem card_tailPerm_mul (H : Type) [Fintype H] [Nonempty H] [DecidableEq H] (c₀ : H) :
    Fintype.card H * Fintype.card (TailPerm H c₀) = Fintype.card (Fin (Fintype.card H) ≃ H) := by
  let i0 : Fin (Fintype.card H) := ⟨0, Fintype.card_pos⟩
  have hConst (c : H) : Fintype.card (TailPerm H c) = Fintype.card (TailPerm H c₀) :=
    Fintype.card_congr
      { toFun := fun ⟨π, hπ⟩ => ⟨π.trans (Equiv.swap c c₀), by
          simp only [Equiv.trans_apply, hπ, Equiv.swap_apply_left]⟩
        invFun := fun ⟨π, hπ⟩ => ⟨π.trans (Equiv.swap c c₀), by
          simp only [Equiv.trans_apply, hπ, Equiv.swap_apply_right]⟩
        left_inv := fun ⟨π, _⟩ => Subtype.ext (by ext i; simp only [Equiv.trans_apply,
          Equiv.swap_apply_self])
        right_inv := fun ⟨π, _⟩ => Subtype.ext (by ext i; simp only [Equiv.trans_apply,
          Equiv.swap_apply_self]) }
  have hSum : ∑ c : H, Fintype.card (TailPerm H c) = Fintype.card (Fin (Fintype.card H) ≃ H) := by
    simp only [TailPerm, Fintype.card_subtype]
    rw [← Finset.card_univ (α := Fin (Fintype.card H) ≃ H)]
    exact (Finset.card_eq_sum_card_fiberwise
      (f := fun π : Fin (Fintype.card H) ≃ H => π i0) fun _ _ => Finset.mem_univ _).symm
  calc Fintype.card H * Fintype.card (TailPerm H c₀)
      = ∑ _ : H, Fintype.card (TailPerm H c₀) := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = ∑ c : H, Fintype.card (TailPerm H c) := Finset.sum_congr rfl fun c _ => (hConst c).symm
    _ = Fintype.card (Fin (Fintype.card H) ≃ H) := hSum

private theorem uniform_tailPerm_map_val (H : Type) [Fintype H] [Nonempty H] [DecidableEq H] :
    ((PMF.uniformOfFintype H).bind fun c₀ =>
      (PMF.uniformOfFintype (TailPerm H c₀)).map Subtype.val) =
      (@PMF.uniformOfFintype (Fin (Fintype.card H) ≃ H) _ ⟨(Fintype.equivFin H).symm⟩) := by
  classical
  let N := Fintype.card H
  let i0 : Fin N := ⟨0, Fintype.card_pos⟩
  have hNon : Nonempty (Fin N ≃ H) := ⟨(Fintype.equivFin H).symm⟩
  ext π
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun c₀ _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  have hMapAt (c₀ : H) : ((PMF.uniformOfFintype (TailPerm H c₀)).map Subtype.val π).toReal =
      if π i0 = c₀ then (Fintype.card (TailPerm H c₀) : ℝ)⁻¹ else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    by_cases h : π i0 = c₀
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨π, h⟩]
      · simp only [↓reduceIte, Probability.PMF.uniformOfFintype_apply]
        ennreal_to_real
      · intro σ _ hne
        simp only [show π ≠ σ.val from fun heq => hne (Subtype.ext heq.symm), ↓reduceIte]
      · intro hAbs; exact absurd (Finset.mem_univ _) hAbs
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_zero fun σ _ => by
        simp only [show π ≠ σ.val from fun heq => h (heq ▸ σ.property), ↓reduceIte],
        ENNReal.toReal_zero]
  trans ∑ c₀ : H, (N : ℝ)⁻¹ * (if π i0 = c₀ then (Fintype.card (TailPerm H c₀) : ℝ)⁻¹ else 0)
  · refine Finset.sum_congr rfl fun c₀ _ => ?_
    rw [ENNReal.toReal_mul, Probability.PMF.uniformOfFintype_apply, hMapAt c₀]
    ennreal_to_real
    rfl
  · simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (π i0),
      ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ _) h,
      Probability.PMF.uniformOfFintype_apply]
    ennreal_to_real
    have hProd : (N : ℝ) * (Fintype.card (TailPerm H (π i0)) : ℝ) =
        (Fintype.card (Fin N ≃ H) : ℝ) := by exact_mod_cast card_tailPerm_mul H (π i0)
    rw [← mul_inv, hProd]

/-- Sampling `c₀` uniformly from `H` and then a conditioned permutation from `TailPerm H c₀`
yields a uniformly random bijection `Fin |H| ≃ H`. -/
theorem uniform_tailPerm_bind {H γ : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    (f : (Fin (Fintype.card H) ≃ H) → PMF γ) :
    ((PMF.uniformOfFintype H).bind fun c₀ =>
      (PMF.uniformOfFintype (TailPerm H c₀)).bind fun π => f π.val) =
      (@PMF.uniformOfFintype (Fin (Fintype.card H) ≃ H) _
        ⟨(Fintype.equivFin H).symm⟩).bind f := by
  rw [← uniform_tailPerm_map_val H, PMF.bind_bind]
  refine congrArg (PMF.bind (PMF.uniformOfFintype H)) (funext fun c₀ => ?_)
  rw [PMF.bind_map]
  rfl

/-! ## 2. Named Acceptance, Rewound Subroutine, Extractor, and Soundness -/

/-- Bundled witness produced by a 1-round `Q`-query `k`-special-soundness ROM extractor. -/
structure RomExtractedWitness (Query H S β : Type) (Q k : ℕ) where
  /-- Initial coins `s` shared by all extracted executions. -/
  coins : S
  /-- Named query position `j < Q` at which all executions fork. -/
  index : Fin Q
  /-- Common oracle query `q` asked at position `index`. -/
  query : Query
  /-- Pairwise distinct oracle responses `Fin k → H` at `index`. -/
  chals : Fin k → H
  /-- Corresponding accepting prover outputs `Fin k → β`. -/
  resps : Fin k → β

/-- Trace of running an oracle program on fixed answers: optional named query index, output
value, and list of queries made. -/
structure RomRunTrace (Query β : Type) where
  /-- Optional named query position returned by the program. -/
  namedIdx : Option ℕ
  /-- Prover output value. -/
  output : β
  /-- Ordered list of oracle queries asked during execution. -/
  queries : List Query

/-- Deterministic run trace of `P s` on presampled answer tape `ans`. -/
@[expose] def romRunTrace {Query H S β : Type} {Q : ℕ} (default : H)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)) (s : S)
    (ans : Fin Q → H) : RomRunTrace Query β :=
  match OracleComp.runWithAnswers default (P s) (List.ofFn ans) with
  | ((idx, out), qs) => ⟨idx, out, qs⟩

private theorem romRunTrace_eq {Query H S β : Type} {Q : ℕ} (default : H)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)) (s : S)
    (ans : Fin Q → H) :
    let tr := romRunTrace default P s ans
    OracleComp.runWithAnswers default (P s) (List.ofFn ans) =
      ((tr.namedIdx, tr.output), tr.queries) :=
  rfl

/-- Runs `P s` deterministically on presampled answers `ans` and checks whether it validly names
a query position `j < Q` whose query-answer pair `(q, ans j)` and return value `b` satisfy
`accept`. -/
@[expose] def namedAccept {Query H S β : Type} (default : H) (Q : ℕ)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (ans : Fin Q → H) :
    Option (Fin Q × Query × β) :=
  let tr := romRunTrace default P s ans
  match hIdx : OracleComp.validIndex Q tr.queries.length tr.namedIdx with
  | none => none
  | some j =>
    let hlt : j.val < tr.queries.length := (OracleComp.validIndex_eq_some hIdx).2
    let q := tr.queries[j.val]'hlt
    if accept s q (ans j) tr.output then some (j, q, tr.output) else none

/-- Unpacks `namedAccept = some (j, q, b)` into `validIndex`, query, output equality, and
acceptance predicate. -/
theorem namedAccept_eq_some {Query H S β : Type} {default : H} {Q : ℕ}
    {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool} {s : S} {ans : Fin Q → H}
    {j : Fin Q} {q : Query} {b : β}
    (h : namedAccept default Q P accept s ans = some (j, q, b)) :
    let tr := romRunTrace default P s ans
    OracleComp.validIndex Q tr.queries.length tr.namedIdx = some j ∧
      b = tr.output ∧ ∃ hlt : j.val < tr.queries.length,
        tr.queries[j.val]'hlt = q ∧ accept s q (ans j) b = true := by
  dsimp only [namedAccept] at h
  split at h
  · simp only [reduceCtorEq] at h
  · next j' hIdx =>
    split_ifs at h with hAcc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hIdx, rfl, (OracleComp.validIndex_eq_some hIdx).2, rfl, hAcc⟩

private theorem namedAccept_same_prefix_query {Query H S β : Type} {default : H} {Q : ℕ}
    {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool} {s : S} {ans₁ ans₂ : Fin Q → H}
    {j : Fin Q} {q₁ q₂ : Query} {b₁ b₂ : β}
    (h₁ : namedAccept default Q P accept s ans₁ = some (j, q₁, b₁))
    (h₂ : namedAccept default Q P accept s ans₂ = some (j, q₂, b₂))
    (hTake : (List.ofFn ans₁).take j.val = (List.ofFn ans₂).take j.val) :
    q₁ = q₂ := by
  obtain ⟨_, _, hlt₁, hq₁, _⟩ := namedAccept_eq_some h₁
  obtain ⟨_, _, hlt₂, hq₂, _⟩ := namedAccept_eq_some h₂
  have hTakeRun := OracleComp.take_runWithAnswers default (P s) hTake
  rw [romRunTrace_eq default P s ans₁, romRunTrace_eq default P s ans₂] at hTakeRun
  dsimp only at hTakeRun
  have hSome : (some q₁ : Option Query) = some q₂ := by
    calc (some q₁ : Option Query)
        = (romRunTrace default P s ans₁).queries[j.val]? := by
          rw [← hq₁, List.getElem?_eq_getElem hlt₁]
      _ = ((romRunTrace default P s ans₁).queries.take (j.val + 1))[j.val]? := by
          rw [List.getElem?_take, ite_eq_left_iff.mpr fun h => absurd (Nat.lt_succ_self j.val) h]
      _ = ((romRunTrace default P s ans₂).queries.take (j.val + 1))[j.val]? :=
          congrArg (·[j.val]?) hTakeRun
      _ = (romRunTrace default P s ans₂).queries[j.val]? := by
          rw [List.getElem?_take, ite_eq_left_iff.mpr fun h => absurd (Nat.lt_succ_self j.val) h]
      _ = some q₂ := by rw [← hq₂, List.getElem?_eq_getElem hlt₂]
  exact Option.some.inj hSome

/-- Probability over coins `s ← first` and uniform answers `ans ← U(Fin Q → H)` that `P s`
validly names a query and passes `accept`. -/
@[expose] noncomputable def romNamedAcceptProb {Query H S β : Type} [Fintype H] [Nonempty H]
    (default : H) (Q : ℕ) (first : PMF S)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) : ℝ :=
  ((first.bind fun s => (PMF.uniformOfFintype (Fin Q → H)).map fun ans =>
    (namedAccept default Q P accept s ans).isSome) true).toReal

/-- Single-challenge rewound subroutine at named index `j` and prefix tape `ans`: keeps answers
strictly before `j` equal to `ans`, sets answer `c` at `j`, samples fresh suffix answers
`r' ← U(Fin Q → H)` after `j`, and accepts iff `namedAccept` still names `j`. -/
@[expose] noncomputable def romSub {Query H S β : Type} [Fintype H] [Nonempty H]
    (default : H) (Q : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) (ans : Fin Q → H) (c : H) :
    PMF (Option β × ℕ) :=
  (PMF.uniformOfFintype (Fin Q → H)).map fun r' =>
    match namedAccept default Q P accept s (romGlue j ans c r') with
    | some (j', _, b') => (if j' = j then some b' else none, 1)
    | none => (none, 1)

private theorem romSub_romGlue {Query H S β : Type} [Fintype H] [Nonempty H]
    (default : H) (Q : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q)
    (b : Fin Q → H) (t : H) (r : Fin Q → H) :
    romSub default Q P accept s j (romGlue j b t r) = romSub default Q P accept s j b := by
  funext c
  simp only [romSub, romGlue_romGlue]

/-- Every execution of `romSub` records query cost `1`. -/
theorem romSub_cost_eq_one {Query H S β : Type} [Fintype H] [Nonempty H]
    {default : H} {Q : ℕ} {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool} {s : S} {j : Fin Q} {ans : Fin Q → H} {c : H}
    {r : Option β} {dc : ℕ} (h : (r, dc) ∈ (romSub default Q P accept s j ans c).support) :
    dc = 1 := by
  simp only [romSub, PMF.mem_support_map_iff] at h
  obtain ⟨r', _, hr⟩ := h
  cases hN : namedAccept default Q P accept s (romGlue j ans c r') <;>
    simp only [hN] at hr <;> exact (Prod.mk.inj hr).2.symm

/-- Tail without-replacement challenge scan after an accepting initial execution `(j, q, b₀)` on
tape `ans`. -/
@[expose] noncomputable def romScanTail {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) (q : Query)
    (ans : Fin Q → H) (b₀ : β) :
    PMF (Option (RomExtractedWitness Query H S β Q (k' + 1)) × ℕ) := do
  let π ← PMF.uniformOfFintype (TailPerm H (ans j))
  let tail := (List.ofFn π.val).tail
  have hCons : (ans j :: tail).Nodup := by
    have hEq : ans j :: tail = List.ofFn π.val := by
      have h := list_ofFn_head_tail π.val
      rw [π.property] at h
      exact h.symm
    exact hEq ▸ List.nodup_ofFn.mpr π.val.injective
  have hDisj : ∀ x ∈ tail, x ∉ ([ans j] : List H) := fun x hx hmem => by
    rw [List.mem_singleton] at hmem
    subst hmem
    exact (List.nodup_cons.mp hCons).1 hx
  let res ← scanChallenges (k' + 1) (romSub default Q P accept s j ans) k' tail
    [(ans j, b₀)] 1
    (by simp only [List.length_singleton]; omega)
    (by simp only [List.map_cons, List.map_nil, List.nodup_singleton])
    (List.nodup_cons.mp hCons).2 hDisj
  let out : Option (RomExtractedWitness Query H S β Q (k' + 1)) :=
    res.1.map fun ⟨l, hlLen, _⟩ =>
      ⟨s, j, q,
        fun i => (l[i.val]'(by rw [hlLen]; exact i.isLt)).1,
        fun i => (l[i.val]'(by rw [hlLen]; exact i.isLt)).2⟩
  PMF.pure (out, res.2)

/-- Constructive 1-round `k`-special-soundness classical-ROM extractor for a `Q`-query oracle
program `P`: executes `P s` once on uniform presampled answers `ans`, and if `namedAccept` yields
`(j, q, b₀)`, draws a uniformly random tail permutation `π ← U(TailPerm H (ans j))` and scans
the remaining challenges without replacement via `scanChallenges`. -/
@[expose] noncomputable def romTreeExtract1 {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k : ℕ) (first : PMF S)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) :
    PMF (Option (RomExtractedWitness Query H S β Q k) × ℕ) :=
  match k with
  | 0 => do
    let s ← first
    let ans ← PMF.uniformOfFintype (Fin Q → H)
    match namedAccept default Q P accept s ans with
    | none => PMF.pure (none, 1)
    | some (j, q, _) => PMF.pure (some ⟨s, j, q, Fin.elim0, Fin.elim0⟩, 1)
  | k' + 1 => do
    let s ← first
    let ans ← PMF.uniformOfFintype (Fin Q → H)
    match namedAccept default Q P accept s ans with
    | none => PMF.pure (none, 1)
    | some (j, q, b₀) => romScanTail default Q k' P accept s j q ans b₀

private theorem romScanTail_sound {Query H S β : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    {default : H} {Q k' : ℕ} {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool} {s : S} {j : Fin Q} {q : Query}
    {ans : Fin Q → H} {b₀ : β}
    (hNamed0 : namedAccept default Q P accept s ans = some (j, q, b₀))
    {w : RomExtractedWitness Query H S β Q (k' + 1)} {cost : ℕ}
    (hw : (some w, cost) ∈ (romScanTail default Q k' P accept s j q ans b₀).support) :
    w.coins = s ∧ w.index = j ∧ w.query = q ∧ Function.Injective w.chals ∧
      ∀ i : Fin (k' + 1), accept s q (w.chals i) (w.resps i) = true ∧
        ∃ r : Fin Q → H, r j = w.chals i ∧
          namedAccept default Q P accept s r = some (j, q, w.resps i) := by
  unfold romScanTail at hw
  supp_cases hw with ⟨π, ⟨res1, resCost⟩, hRes, hOut, _⟩
  cases res1 with
  | none => simp only [Option.map_none, reduceCtorEq] at hOut
  | some acc =>
    obtain ⟨l, hlLen, hlNodup⟩ := acc
    obtain rfl := Option.some.inj hOut
    let Inv : H → β → Prop := fun c b =>
      accept s q c b = true ∧
        ∃ r : Fin Q → H, r j = c ∧ namedAccept default Q P accept s r = some (j, q, b)
    have hInv0 : ∀ cb ∈ ([(ans j, b₀)] : List (H × β)), Inv cb.1 cb.2 := by
      intro cb hcb
      rw [List.mem_singleton] at hcb
      subst hcb
      exact ⟨(namedAccept_eq_some hNamed0).2.2.choose_spec.2, ans, rfl, hNamed0⟩
    have hInvSub : ∀ c b dc, (some b, dc) ∈ (romSub default Q P accept s j ans c).support →
        Inv c b := by
      intro c b dc hMem
      simp only [romSub, PMF.mem_support_map_iff] at hMem
      obtain ⟨r', _, hMatch⟩ := hMem
      cases hN : namedAccept default Q P accept s (romGlue j ans c r') with
      | none => simp only [hN, Prod.mk.injEq, reduceCtorEq, false_and] at hMatch
      | some jq =>
        rcases jq with ⟨j', q', b'⟩
        simp only [hN] at hMatch
        split_ifs at hMatch with hj
        · subst j'
          obtain rfl := Option.some.inj (Prod.mk.inj hMatch).1
          have hq' : q' = q :=
            (namedAccept_same_prefix_query hNamed0 hN (romGlue_take j ans c r').symm).symm
          subst q'
          have hAcc := (namedAccept_eq_some hN).2.2.choose_spec.2
          rw [romGlue_self] at hAcc
          exact ⟨hAcc, romGlue j ans c r', romGlue_self j ans c r', hN⟩
        · exact absurd (Prod.mk.inj hMatch).1 (by simp only [reduceCtorEq, not_false_eq_true])
    have hResAcc := mem_support_scanChallenges hInvSub hInv0 hRes
    refine ⟨rfl, rfl, rfl, fun i₁ i₂ hCh => ?_, fun i => hResAcc _ (List.getElem_mem _)⟩
    have hMap : (l.map Prod.fst)[i₁.val]'(by rw [List.length_map, hlLen]; exact i₁.isLt) =
        (l.map Prod.fst)[i₂.val]'(by rw [List.length_map, hlLen]; exact i₂.isLt) := by
      rw [List.getElem_map, List.getElem_map]
      exact hCh
    exact Fin.ext ((List.Nodup.getElem_inj_iff hlNodup).mp hMap)

/-- **Soundness of 1-round classical-ROM tree extraction**: every witness `w` output by
`romTreeExtract1` uses supported coins `w.coins ∈ first.support`, pairwise distinct oracle
responses `w.chals`, and valid executions `w.resps` satisfying `accept w.coins w.query (w.chals i)
(w.resps i) = true` whose `w.index`-th query is `w.query`. -/
theorem romTreeExtract1_sound {Query H S β : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    {default : H} {Q k : ℕ} {first : PMF S}
    {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool}
    {w : RomExtractedWitness Query H S β Q k} {cost : ℕ}
    (hw : (some w, cost) ∈ (romTreeExtract1 default Q k first P accept).support) :
    w.coins ∈ first.support ∧ Function.Injective w.chals ∧
      ∀ i : Fin k, accept w.coins w.query (w.chals i) (w.resps i) = true ∧
        ∃ ans : Fin Q → H, ans w.index = w.chals i ∧
          namedAccept default Q P accept w.coins ans = some (w.index, w.query, w.resps i) := by
  cases k with
  | zero =>
    unfold romTreeExtract1 at hw
    supp_cases hw with ⟨s, hs, ans, hMatch⟩
    cases hN : namedAccept default Q P accept s ans with
    | none =>
      simp only [hN, PMF.mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and] at hMatch
    | some jqb =>
      rcases jqb with ⟨j, q, b₀⟩
      simp only [hN, PMF.mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMatch
      obtain ⟨rfl, _⟩ := hMatch
      exact ⟨hs, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k' =>
    unfold romTreeExtract1 at hw
    supp_cases hw with ⟨s, hs, ans, hMatch⟩
    cases hN : namedAccept default Q P accept s ans with
    | none =>
      simp only [hN, PMF.mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and] at hMatch
    | some jqb =>
      rcases jqb with ⟨j, q, b₀⟩
      simp only [hN] at hMatch
      obtain ⟨hCoins, hIdx, hQeq, hInj, hAcc⟩ := romScanTail_sound hN hMatch
      rw [hCoins, hIdx, hQeq]
      exact ⟨hs, hInj, hAcc⟩

private theorem romScanTail_cost_bounds {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    {default : H} {Q k' : ℕ} {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool} {s : S} {j : Fin Q} {q : Query}
    {ans : Fin Q → H} {b₀ : β}
    {out : Option (RomExtractedWitness Query H S β Q (k' + 1))} {cost : ℕ}
    (hw : (out, cost) ∈ (romScanTail default Q k' P accept s j q ans b₀).support) :
    1 ≤ cost ∧ cost ≤ Fintype.card H := by
  unfold romScanTail at hw
  supp_cases hw with ⟨π, res, hRes, _, rfl⟩
  have hGe : 1 ≤ res.2 := scanChallenges_cost_ge hRes
  have hLe := scanChallenges_cost_le (M := 1) (fun _ _ _ h => le_of_eq (romSub_cost_eq_one h)) hRes
  have hLenTail : (List.ofFn π.val).tail.length = Fintype.card H - 1 := by
    simp only [List.length_tail, List.length_ofFn]
  have hPos : 1 ≤ Fintype.card H := Fintype.card_pos
  rw [hLenTail, mul_one] at hLe
  omega

/-- For `k = 0`, every supported execution of `romTreeExtract1` makes exactly `1` run. -/
theorem romTreeExtract1_zero_cost_eq {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    {default : H} {Q : ℕ} {first : PMF S}
    {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool}
    {out : Option (RomExtractedWitness Query H S β Q 0) × ℕ}
    (h : out ∈ (romTreeExtract1 default Q 0 first P accept).support) :
    out.2 = 1 := by
  unfold romTreeExtract1 at h
  supp_cases h with ⟨s, _, ans, hMatch⟩
  cases hN : namedAccept default Q P accept s ans <;>
    simp only [hN, PMF.mem_support_pure_iff] at hMatch <;>
    exact congrArg Prod.snd hMatch

/-- Every execution of `romTreeExtract1` makes between `1` and `|H|` calls to `P`. -/
theorem romTreeExtract1_cost_le {Query H S β : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    {default : H} {Q k : ℕ} {first : PMF S}
    {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool}
    {out : Option (RomExtractedWitness Query H S β Q k) × ℕ}
    (h : out ∈ (romTreeExtract1 default Q k first P accept).support) :
    1 ≤ out.2 ∧ out.2 ≤ Fintype.card H := by
  cases k with
  | zero =>
    rw [romTreeExtract1_zero_cost_eq h]
    exact ⟨le_rfl, Fintype.card_pos⟩
  | succ k' =>
    unfold romTreeExtract1 at h
    supp_cases h with ⟨s, _, ans, hMatch⟩
    cases hN : namedAccept default Q P accept s ans with
    | none =>
      simp only [hN, PMF.mem_support_pure_iff] at hMatch
      exact (congrArg Prod.snd hMatch).symm ▸ ⟨le_rfl, Fintype.card_pos⟩
    | some jqb =>
      rcases jqb with ⟨j, q, b₀⟩
      simp only [hN] at hMatch
      exact romScanTail_cost_bounds hMatch

/-- Summability of run counts under `romTreeExtract1`. -/
theorem romTreeExtract1_runs_summable {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k : ℕ) (first : PMF S)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) :
    Summable fun out : Option (RomExtractedWitness Query H S β Q k) × ℕ =>
      (romTreeExtract1 default Q k first P accept out).toReal * (out.2 : ℝ) := by
  have hm := Probability.PMF.summable_toReal (romTreeExtract1 default Q k first P accept)
  refine (hm.mul_right (Fintype.card H : ℝ)).of_nonneg_of_le
    (fun out => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) fun out => ?_
  by_cases hMem : out ∈ (romTreeExtract1 default Q k first P accept).support
  · exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast (romTreeExtract1_cost_le hMem).2) ENNReal.toReal_nonneg
  · rw [((romTreeExtract1 default Q k first P accept).apply_eq_zero_iff out).mpr hMem,
      ENNReal.toReal_zero, zero_mul, zero_mul]

/-! ## 3. Presampling Coupling of `romScanTail` and Branch Extraction -/

private theorem tailPerm_detScan_congr {H : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    {c₁ c₂ : H} (hc : c₁ = c₂) (k' : ℕ) (pSub : H → PMF (Bool × Fin 2)) :
    ((PMF.uniformOfFintype (TailPerm H c₁)).bind fun π =>
      (Probability.PMF.pi pSub).map fun ω => detScan ω k' (List.ofFn π.val).tail 1) =
      ((PMF.uniformOfFintype (TailPerm H c₂)).bind fun π =>
        (Probability.PMF.pi pSub).map fun ω => detScan ω k' (List.ofFn π.val).tail 1) := by
  subst hc
  rfl

private theorem romScanTail_map_eq {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) (q : Query)
    (b : Fin Q → H) (t : H) (r : Fin Q → H) (b₀ : β) :
    let pSub : H → PMF (Bool × Fin 2) := fun c =>
      (romSub default Q P accept s j b c).map (summary 1)
    (romScanTail default Q k' P accept s j q (romGlue j b t r) b₀).map
        (fun x => (x.1.isSome, x.2)) =
      (PMF.uniformOfFintype (TailPerm H t)).bind fun π =>
        (Probability.PMF.pi pSub).map fun ω => detScan ω k' (List.ofFn π.val).tail 1 := by
  intro pSub
  have hSub : romSub default Q P accept s j (romGlue j b t r) = romSub default Q P accept s j b :=
    romSub_romGlue default Q P accept s j b t r
  refine Eq.trans ?_ (tailPerm_detScan_congr (romGlue_self j b t r) k' pSub)
  simp only [romScanTail, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (TailPerm H (romGlue j b t r j))))
    (funext fun π => ?_)
  have hScan := scanChallenges_map_eq_detScan
    (romSub default Q P accept s j (romGlue j b t r)) (M := 1)
    (fun _ _ _ h => le_of_eq (romSub_cost_eq_one h))
    (total := k' + 1) (need := k') (cs := (List.ofFn π.val).tail) (acc := [(romGlue j b t r j, b₀)])
    (cost := 1)
    (hLen := by simp only [List.length_singleton]; omega)
    (hNodup := by simp only [List.map_cons, List.map_nil, List.nodup_singleton])
    (hCsNodup := (List.nodup_cons.mp ((π.property ▸ list_ofFn_head_tail π.val) ▸
      List.nodup_ofFn.mpr π.val.injective)).2)
    (hDisj := fun x hx hmem => by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hmem
      subst hmem
      exact (List.nodup_cons.mp ((π.property ▸ list_ofFn_head_tail π.val) ▸
        List.nodup_ofFn.mpr π.val.injective)).1 hx)
  simp only [PMF.pure_map, Option.isSome_map, hSub]
  rw [← PMF.bind_pure_comp, hSub] at hScan
  exact hScan

/-- Single named-query branch execution returning `(extractedBool, runCost)` whenever `namedAccept`
selects index `j`, and `(false, 1)` otherwise. -/
@[expose] noncomputable def branchStep {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) (ans : Fin Q → H) :
    PMF (Bool × ℕ) :=
  match namedAccept default Q P accept s ans with
  | some (j', q, b₀) =>
    if j' = j then
      (romScanTail default Q k' P accept s j' q ans b₀).map fun x => (x.1.isSome, x.2)
    else PMF.pure (false, 1)
  | none => PMF.pure (false, 1)

private theorem branchStep_pointwise {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) (b : Fin Q → H)
    (t : H) (r : Fin Q → H) :
    let pSub : H → PMF (Bool × Fin 2) := fun c =>
      (romSub default Q P accept s j b c).map (summary 1)
    let subFn : Option (Fin Q × Query × β) → Option β × ℕ
      | some (j', _, b') => (if j' = j then some b' else none, 1)
      | none => (none, 1)
    branchStep default Q k' P accept s j (romGlue j b t r) =
      (PMF.uniformOfFintype (TailPerm H t)).bind fun π =>
        (Probability.PMF.pi pSub).map fun ω =>
          let sm := summary 1 (subFn (namedAccept default Q P accept s (romGlue j b t r)))
          if sm.1 then detScan ω k' (List.ofFn π.val).tail sm.2.val
          else (false, sm.2.val) := by
  intro pSub subFn
  dsimp only [branchStep]
  cases hN : namedAccept default Q P accept s (romGlue j b t r) with
  | none =>
    simp only [subFn, summary, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.min_self]
    have h1 : (Probability.PMF.pi pSub).map (fun _ => (false, 1)) = PMF.pure (false, 1) :=
      PMF.map_const _ _
    simp only [h1, PMF.bind_const]
  | some jqb =>
    rcases jqb with ⟨j', q, b₀⟩
    by_cases hj : j' = j
    · subst hj
      simp only [subFn, summary, ↓reduceIte, Option.isSome_some, Nat.min_self]
      exact romScanTail_map_eq default Q k' P accept s j' q b t r b₀
    · simp only [subFn, summary, hj, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
        Nat.min_self]
      have h1 : (Probability.PMF.pi pSub).map (fun _ => (false, 1)) = PMF.pure (false, 1) :=
        PMF.map_const _ _
      simp only [h1, PMF.bind_const]

private theorem branchStep_coupled {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) (b : Fin Q → H) :
    let pSub : H → PMF (Bool × Fin 2) := fun c =>
      (romSub default Q P accept s j b c).map (summary 1)
    ((PMF.uniformOfFintype H).bind fun t =>
      (PMF.uniformOfFintype (Fin Q → H)).bind fun r =>
        branchStep default Q k' P accept s j (romGlue j b t r)) =
      (Probability.PMF.pi pSub).bind fun ω =>
        (@PMF.uniformOfFintype (Fin (Fintype.card H) ≃ H) _
          ⟨(Fintype.equivFin H).symm⟩).map fun π => detExtract (k' + 1) ω π := by
  classical
  intro pSub
  have hInner (t : H) :
      ((PMF.uniformOfFintype (Fin Q → H)).bind fun r =>
        branchStep default Q k' P accept s j (romGlue j b t r)) =
      (PMF.uniformOfFintype (TailPerm H t)).bind fun π =>
        (Probability.PMF.pi pSub).map fun ω => detExtract (k' + 1) ω π.val := by
    let subFn (r : Fin Q → H) : Option β × ℕ :=
      match namedAccept default Q P accept s (romGlue j b t r) with
      | some (j', _, b') => (if j' = j then some b' else none, 1)
      | none => (none, 1)
    have hMapP :
        (PMF.uniformOfFintype (Fin Q → H)).map (fun r => summary 1 (subFn r)) = pSub t := by
      dsimp only [pSub, romSub]
      rw [PMF.map_comp]
      rfl
    rw [congrArg (PMF.bind _) (funext fun r =>
        branchStep_pointwise default Q k' P accept s j b t r), PMF.bind_comm]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (TailPerm H t))) (funext fun π => ?_)
    have hDet := detScan_head_bind_eq_detExtract k' pSub π.val
    rw [π.property] at hDet
    rw [← hDet, ← hMapP, PMF.bind_map]
    rfl
  rw [congrArg (PMF.bind (PMF.uniformOfFintype H)) (funext hInner),
    uniform_tailPerm_bind fun π =>
      (Probability.PMF.pi pSub).map fun ω => detExtract (k' + 1) ω π]
  pmf_swap

/-- Couples the `j`-th named-query branch of `romTreeExtract1` to `detExtract` on presampled
`romSub` summaries `pSub` and uniform permutation `π`. -/
theorem bind_branchStep_eq_detExtract {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) :
    (PMF.uniformOfFintype (Fin Q → H)).bind (branchStep default Q k' P accept s j) =
      (PMF.uniformOfFintype (Fin Q → H)).bind fun b =>
        let pSub : H → PMF (Bool × Fin 2) := fun c =>
          (romSub default Q P accept s j b c).map (summary 1)
        (Probability.PMF.pi pSub).bind fun ω =>
          (@PMF.uniformOfFintype (Fin (Fintype.card H) ≃ H) _
            ⟨(Fintype.equivFin H).symm⟩).map fun π => detExtract (k' + 1) ω π := by
  rw [← bind_romGlue j (branchStep default Q k' P accept s j)]
  exact congrArg (PMF.bind (PMF.uniformOfFintype (Fin Q → H)))
    (funext fun b => branchStep_coupled default Q k' P accept s j b)

-- Non-vacuous 1-round `Q = 1`, `k = 2` classical-ROM witness over `H = Fin 3`:
-- `P` makes one query `()` and names index `0`; `accept` passes on `{0, 1}` and rejects `2`,
-- so `romTreeExtract1` extracts a valid 2-transcript witness with `1 ≤ cost ≤ 3` and
-- `romNamedAcceptProb = 2 / 3 ∈ (0, 1)`.
private example :
    let P : Unit → OracleComp (fun _ : Unit => Fin 3) (Option ℕ × Fin 3) :=
      fun _ => OracleComp.query () >>= fun h => pure (some 0, h)
    let accept : Unit → Unit → Fin 3 → Fin 3 → Bool := fun _ _ h b => decide (h ≠ 2 ∧ b = h)
    (∃ w cost, (some w, cost) ∈ (romTreeExtract1 (0 : Fin 3) 1 2 (PMF.pure ()) P accept).support ∧
        Function.Injective w.chals ∧ 1 ≤ cost ∧ cost ≤ 3) ∧
      (∀ w cost, (some w, cost) ∈ (romTreeExtract1 (0 : Fin 3) 1 2 (PMF.pure ()) P accept).support →
        ∀ i : Fin 2, w.chals i ≠ 2) := by
  intro P accept
  have hAcc0 : namedAccept (0 : Fin 3) 1 P accept () (fun _ => 0) = some (0, (), 0) := by
    simp only [namedAccept, romRunTrace, P, accept, OracleComp.runWithAnswers_query_bind,
      OracleComp.runWithAnswers_pure, List.ofFn_succ, List.ofFn_zero, OracleComp.validIndex]
    decide
  have hAcc1 : namedAccept (0 : Fin 3) 1 P accept () (fun _ => 1) = some (0, (), 1) := by
    simp only [namedAccept, romRunTrace, P, accept, OracleComp.runWithAnswers_query_bind,
      OracleComp.runWithAnswers_pure, List.ofFn_succ, List.ofFn_zero, OracleComp.validIndex]
    decide
  refine ⟨?_, fun w cost hw i => ?_⟩
  · let π0 : TailPerm (Fin 3) 0 := ⟨Equiv.refl (Fin 3), rfl⟩
    let ω0 : Fin 3 → Bool × Fin 2 := fun c => (decide (c ≠ 2), ⟨1, by decide⟩)
    have hω0 (c : Fin 3) : ω0 c ∈ ((romSub (0 : Fin 3) 1 P accept () 0 (fun _ => 0) c).map
        (summary 1)).support := by
      simp only [romSub, PMF.map_comp, PMF.mem_support_map_iff]
      refine ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
      have hG : romGlue (0 : Fin 1) (fun _ => (0 : Fin 3)) c (fun _ => 0) = fun _ => c := by
        funext j; fin_cases j; rfl
      rw [Function.comp_apply, hG]
      fin_cases c
      · change summary 1 (match namedAccept (0 : Fin 3) 1 P accept () (fun _ => 0) with
          | some (j', _, b') => (if j' = 0 then some b' else none, 1) | none => (none, 1)) = ω0 0
        rw [hAcc0]; rfl
      · change summary 1 (match namedAccept (0 : Fin 3) 1 P accept () (fun _ => 1) with
          | some (j', _, b') => (if j' = 0 then some b' else none, 1) | none => (none, 1)) = ω0 1
        rw [hAcc1]; rfl
      · have hAcc2 : namedAccept (0 : Fin 3) 1 P accept () (fun _ => 2) = none := by
          simp only [namedAccept, romRunTrace, P, accept, OracleComp.runWithAnswers_query_bind,
            OracleComp.runWithAnswers_pure, List.ofFn_succ, List.ofFn_zero, OracleComp.validIndex]
          decide
        change summary 1 (match namedAccept (0 : Fin 3) 1 P accept () (fun _ => 2) with
          | some (j', _, b') => (if j' = 0 then some b' else none, 1) | none => (none, 1)) = ω0 2
        rw [hAcc2]; rfl
    have hMap := romScanTail_map_eq (0 : Fin 3) 1 1 P accept () 0 () (fun _ => 0) 0 (fun _ => 0) 0
    have hG0 : romGlue (0 : Fin 1) (fun _ => (0 : Fin 3)) 0 (fun _ => 0) = fun _ => 0 := by
      funext j; fin_cases j; rfl
    rw [hG0] at hMap
    have hTrue : (true, 2) ∈ ((romScanTail (0 : Fin 3) 1 1 P accept () 0 () (fun _ => 0) 0).map
        fun x => (x.1.isSome, x.2)).support := by
      rw [hMap, PMF.mem_support_bind_iff]
      refine ⟨π0, PMF.mem_support_uniformOfFintype _, ?_⟩
      rw [PMF.mem_support_map_iff]
      refine ⟨ω0, (Probability.PMF.mem_support_pi_iff _ _).mpr hω0, ?_⟩
      decide
    rw [PMF.mem_support_map_iff] at hTrue
    obtain ⟨⟨wOpt, cost⟩, hTailMem, hEq⟩ := hTrue
    cases wOpt with
    | none => simp only [Option.isSome_none, Prod.mk.injEq, Bool.false_eq_true, false_and] at hEq
    | some w =>
      have hw : (some w, cost) ∈
          (romTreeExtract1 (0 : Fin 3) 1 2 (PMF.pure ()) P accept).support := by
        unfold romTreeExtract1
        simp only [Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff]
        refine ⟨(), by simp only [PMF.mem_support_pure_iff], fun _ => 0,
          PMF.mem_support_uniformOfFintype _, ?_⟩
        rwa [hAcc0]
      exact ⟨w, cost, hw, (romTreeExtract1_sound hw).2.1, romTreeExtract1_cost_le hw⟩
  · have hA := ((romTreeExtract1_sound hw).2.2 i).1
    simp only [accept, decide_eq_true_eq] at hA
    exact hA.1

end Cslib.Crypto.Protocols.TreeSpecialSound
