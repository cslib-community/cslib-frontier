/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.AdaptivePRF
public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Random-Oracle Merkle-Damgard Definitions

This module defines the salted Merkle-Damgard iterative hash over a single salted compression
oracle `H : Salt x (CV x MDBlock B L) -> CV` with domain-separated length padding:

* `MDBlock B L` separates message data blocks (`data b`) from the terminal length block (`len n`)
  carrying the exact message length in `Fin (L + 1)`.
* `MDMsg B L` consists of finite block lists `xs : List B` of length at most `L`.
* `saltedMDPad m = m.val.map .data ++ [.len |m|]` is injective, prefix-free, and suffix-free,
  preventing both length-extension and boundary ambiguity across variable lengths.
* `saltedMDEval H a iv m` folds `saltedMDCompress H a` from initial chaining value `iv` over
  `saltedMDPad m`.

We also define the collision experiment (`saltedMDCollExp`, `saltedMDCollGame`) and, reusing
`Cslib.Crypto.AIROM.AdaptivePRF`, the secret-IV keyed-PRF experiments (`saltedMDRealExp`,
`saltedMDIdealExp`, `saltedMDRealGame`, `saltedMDIdealGame`) and prefix-free EUF-CMA experiment
(`saltedMDMacExp`, `saltedMDMacGame`), together with exact query bounds valid at all boundaries
including `L = 0` and `q = 0`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedMD.MDBlock`, `Cslib.Crypto.AIROM.SaltedMD.MDMsg`,
  `Cslib.Crypto.AIROM.SaltedMD.OracleDom`.
* `Cslib.Crypto.AIROM.SaltedMD.saltedMDCompress`, `Cslib.Crypto.AIROM.SaltedMD.saltedMDPad`,
  `Cslib.Crypto.AIROM.SaltedMD.mdFold`, `Cslib.Crypto.AIROM.SaltedMD.mdFoldM`,
  `Cslib.Crypto.AIROM.SaltedMD.saltedMDEval`, `Cslib.Crypto.AIROM.SaltedMD.saltedMDEvalM`.
* `Cslib.Crypto.AIROM.SaltedMD.MDCollOutput`, `Cslib.Crypto.AIROM.SaltedMD.saltedMDCollExp`,
  `Cslib.Crypto.AIROM.SaltedMD.saltedMDCollGame`.
* `Cslib.Crypto.AIROM.SaltedMD.saltedMDRealExp`, `Cslib.Crypto.AIROM.SaltedMD.saltedMDIdealExp`,
  `Cslib.Crypto.AIROM.SaltedMD.saltedMDMacExp` and their `AI-ROM` game wrappers.

## Main results

* `Cslib.Crypto.AIROM.SaltedMD.saltedMDPad_injective`,
  `Cslib.Crypto.AIROM.SaltedMD.saltedMDPad_prefixFree`,
  `Cslib.Crypto.AIROM.SaltedMD.saltedMDPad_suffixFree`.
* `Cslib.Crypto.AIROM.SaltedMD.run_mdFoldM`, `Cslib.Crypto.AIROM.SaltedMD.run_saltedMDEvalM`.
* `Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_saltedMDCollExp`,
  `Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_saltedMDRealExp`,
  `Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_saltedMDIdealExp`,
  `Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_saltedMDMacExp`.
* `Cslib.Crypto.AIROM.SaltedMD.saltedMD_prf_advantage_eq_zero_of_queries_zero`.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain-Separated Blocks, Bounded Messages, and Padding -/

/-- Domain-separated input block for salted Merkle-Damgard compression: `data b` carries one
message block, and `len n` is the terminal length-strengthening block. -/
public inductive MDBlock (B : Type) (L : ℕ) where
  /-- A message payload block. -/
  | data (b : B)
  /-- The terminal domain-separated length block. -/
  | len (n : Fin (L + 1))
  deriving DecidableEq

/-- `Fintype` instance on `MDBlock B L` via equivalence with `B + Fin (L + 1)`. -/
public instance instFintypeMDBlock (B : Type) [Fintype B] (L : ℕ) : Fintype (MDBlock B L) :=
  Fintype.ofEquiv (B ⊕ Fin (L + 1))
    { toFun := fun
        | Sum.inl b => .data b
        | Sum.inr n => .len n
      invFun := fun
        | .data b => Sum.inl b
        | .len n => Sum.inr n
      left_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr _ => rfl
      right_inv := fun
        | .data _ => rfl
        | .len _ => rfl }

/-- Bounded variable-length messages of at most `L` blocks over alphabet `B`. -/
public abbrev MDMsg (B : Type) (L : ℕ) : Type := {xs : List B // xs.length ≤ L}

/-- `Fintype` instance on `MDMsg B L` via equivalence with `Sigma l : Fin (L + 1), Fin l -> B`. -/
public instance instFintypeMDMsg (B : Type) [Fintype B] (L : ℕ) : Fintype (MDMsg B L) :=
  let e : MDMsg B L ≃ Σ ℓ : Fin (L + 1), Fin ℓ.val → B :=
    { toFun := fun m => ⟨⟨m.val.length, Nat.lt_succ_of_le m.property⟩, fun i => m.val.get i⟩
      invFun := fun p => ⟨List.ofFn p.2, by simp [Nat.le_of_lt_succ p.1.isLt]⟩
      left_inv := fun m => Subtype.ext (List.ofFn_get m.val)
      right_inv := fun ⟨⟨_, _⟩, f⟩ => by
        refine Sigma.ext (Fin.ext (by simp)) (Function.hfunext (by simp) fun i j hij => ?_)
        have hv : i.val = j.val := (Fin.heq_ext_iff (by simp)).mp hij
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        exact heq_of_eq (congrArg f (Fin.ext hv)) }
  Fintype.ofEquiv _ e.symm

/-- Oracle domain for the salted Merkle-Damgard compression function `H(a, (cv, blk))`. -/
public abbrev OracleDom (Salt CV B : Type) (L : ℕ) : Type := Salt × (CV × MDBlock B L)

/-- Domain-separated length-padded encoding of a bounded message `m : MDMsg B L`. -/
@[expose] public def saltedMDPad {B : Type} {L : ℕ} (m : MDMsg B L) : List (MDBlock B L) :=
  m.val.map .data ++ [.len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩]

/-- `saltedMDPad m` has length `m.val.length + 1`. -/
@[simp] public theorem saltedMDPad_length {B : Type} {L : ℕ} (m : MDMsg B L) :
    (saltedMDPad m).length = m.val.length + 1 := by
  simp [saltedMDPad]

/-- `saltedMDPad m` has length at most `L + 1`. -/
public theorem saltedMDPad_length_le {B : Type} {L : ℕ} (m : MDMsg B L) :
    (saltedMDPad m).length ≤ L + 1 := by
  simpa [saltedMDPad] using Nat.add_le_add_right m.property 1

/-- `saltedMDPad m` is always nonempty. -/
public theorem saltedMDPad_ne_nil {B : Type} {L : ℕ} (m : MDMsg B L) :
    saltedMDPad m ≠ [] := by
  simp [saltedMDPad]

/-- `saltedMDPad` is injective on `MDMsg B L`. -/
public theorem saltedMDPad_injective {B : Type} {L : ℕ} :
    Function.Injective (saltedMDPad (B := B) (L := L)) := by
  intro m₁ m₂ h
  have hmap : m₁.val.map (MDBlock.data (L := L)) = m₂.val.map MDBlock.data :=
    (List.append_inj_left' h rfl)
  have hdata : Function.Injective (MDBlock.data (B := B) (L := L)) := fun _ _ e =>
    MDBlock.data.inj e
  exact Subtype.ext (List.map_injective_iff.mpr hdata hmap)

/-- `saltedMDPad` is prefix-free: if `saltedMDPad m1 <+: saltedMDPad m2` then `m1 = m2`. -/
public theorem saltedMDPad_prefixFree {B : Type} {L : ℕ} {m₁ m₂ : MDMsg B L}
    (hp : saltedMDPad m₁ <+: saltedMDPad m₂) : m₁ = m₂ := by
  have hlen : m₁.val.length ≤ m₂.val.length := by
    have h := hp.length_le
    simpa [saltedMDPad] using h
  by_cases hlt : m₁.val.length < m₂.val.length
  · obtain ⟨t, ht⟩ := hp
    have hget : (saltedMDPad m₁)[m₁.val.length]? =
        (saltedMDPad m₂)[m₁.val.length]? := by
      have hi : m₁.val.length < (saltedMDPad m₁).length := by simp [saltedMDPad]
      have h := congrArg (fun l => l[m₁.val.length]?) ht
      rwa [List.getElem?_append_left hi] at h
    have hi : m₁.val.length < (m₂.val.map (MDBlock.data (L := L))).length := by
      simp [hlt]
    rw [show saltedMDPad m₂ =
        m₂.val.map .data ++ [.len ⟨m₂.val.length, Nat.lt_succ_of_le m₂.property⟩] from rfl,
      List.getElem?_append_left hi, List.getElem?_map,
      List.getElem?_eq_getElem hlt] at hget
    have hi1 : m₁.val.length < (saltedMDPad m₁).length := by simp [saltedMDPad]
    rw [List.getElem?_eq_getElem hi1] at hget
    have hlen1 : (saltedMDPad m₁)[m₁.val.length]'hi1 =
        .len ⟨m₁.val.length, Nat.lt_succ_of_le m₁.property⟩ := by simp [saltedMDPad]
    rw [hlen1] at hget
    simp at hget
  · have heqLen : (saltedMDPad m₁).length = (saltedMDPad m₂).length := by
      simp [saltedMDPad]
      omega
    obtain ⟨t, ht⟩ := hp
    have ht0 : t = [] := by
      have hl := congrArg List.length ht
      simp only [List.length_append, heqLen] at hl
      exact List.length_eq_zero_iff.mp (by omega)
    rw [ht0, List.append_nil] at ht
    exact saltedMDPad_injective ht

/-- `saltedMDPad` is suffix-free: if `saltedMDPad m1 <:+ saltedMDPad m2` then `m1 = m2`. -/
public theorem saltedMDPad_suffixFree {B : Type} {L : ℕ} {m₁ m₂ : MDMsg B L}
    (hs : saltedMDPad m₁ <:+ saltedMDPad m₂) : m₁ = m₂ := by
  obtain ⟨t, ht⟩ := hs
  have hlast : (saltedMDPad m₁).getLast (saltedMDPad_ne_nil m₁) =
      (saltedMDPad m₂).getLast (saltedMDPad_ne_nil m₂) := by
    have hl := congrArg (fun l => l.getLast?) ht
    rw [List.getLast?_append_of_ne_nil _ (saltedMDPad_ne_nil m₁),
      List.getLast?_eq_some_getLast (saltedMDPad_ne_nil m₁),
      List.getLast?_eq_some_getLast (saltedMDPad_ne_nil m₂)] at hl
    exact Option.some.inj hl
  simp only [saltedMDPad, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast_singleton, MDBlock.len.injEq, Fin.mk.injEq] at hlast
  have ht0 : t = [] := by
    have hl := congrArg List.length ht
    simp only [saltedMDPad, List.length_append, List.length_map, List.length_singleton, hlast] at hl
    exact List.length_eq_zero_iff.mp (by omega)
  rw [ht0, List.nil_append] at ht
  exact saltedMDPad_injective ht

/-! ### Salted Merkle-Damgard Compression and Iteration -/

variable {Salt CV B State : Type} {L : ℕ}

/-- Salted Merkle-Damgard compression step `H (a, (cv, blk))`. -/
@[expose] public def saltedMDCompress (H : OracleDom Salt CV B L → CV)
    (a : Salt) (cv : CV) (blk : MDBlock B L) : CV :=
  H (a, (cv, blk))

/-- Pure iteration of `saltedMDCompress H a` over a block list starting from `cv`. -/
@[expose] public def mdFold (H : OracleDom Salt CV B L → CV)
    (a : Salt) (cv : CV) (blks : List (MDBlock B L)) : CV :=
  blks.foldl (saltedMDCompress H a) cv

/-- Unfold `mdFold` on the empty list. -/
@[simp] public theorem mdFold_nil (H : OracleDom Salt CV B L → CV) (a : Salt) (cv : CV) :
    mdFold H a cv [] = cv := rfl

/-- Unfold `mdFold` on a cons list. -/
@[simp] public theorem mdFold_cons (H : OracleDom Salt CV B L → CV) (a : Salt) (cv : CV)
    (blk : MDBlock B L) (blks : List (MDBlock B L)) :
    mdFold H a cv (blk :: blks) = mdFold H a (saltedMDCompress H a cv blk) blks := rfl

/-- `mdFold` commutes with list append. -/
@[simp] public theorem mdFold_append (H : OracleDom Salt CV B L → CV) (a : Salt) (cv : CV)
    (xs ys : List (MDBlock B L)) :
    mdFold H a cv (xs ++ ys) = mdFold H a (mdFold H a cv xs) ys := by
  simp [mdFold, List.foldl_append]

/-- Pure evaluation of the salted length-padded Merkle-Damgard hash. -/
@[expose] public def saltedMDEval (H : OracleDom Salt CV B L → CV)
    (a : Salt) (iv : CV) (m : MDMsg B L) : CV :=
  mdFold H a iv (saltedMDPad m)

/-- Unfold `saltedMDEval` into the data-block chain followed by the terminal length call. -/
public theorem saltedMDEval_eq (H : OracleDom Salt CV B L → CV) (a : Salt) (iv : CV)
    (m : MDMsg B L) :
    saltedMDEval H a iv m =
      saltedMDCompress H a (mdFold H a iv (m.val.map .data))
        (.len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩) := by
  simp [saltedMDEval, saltedMDPad, mdFold, List.foldl_append]

/-- Oracle-query iteration of `saltedMDCompress` over a block list starting from `cv`. -/
@[expose] public noncomputable def mdFoldM (a : Salt) (cv : CV) :
    List (MDBlock B L) → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) CV
  | [] => pure cv
  | blk :: blks => do
    let cv' ← ProbOracleComp.query (a, (cv, blk))
    mdFoldM a cv' blks

/-- Oracle-query evaluation of the salted length-padded Merkle-Damgard hash. -/
@[expose] public noncomputable def saltedMDEvalM (a : Salt) (iv : CV) (m : MDMsg B L) :
    ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) CV :=
  mdFoldM a iv (saltedMDPad m)

/-- `mdFoldM` makes at most `blks.length` oracle queries. -/
public theorem isQueryBounded_mdFoldM (a : Salt) :
    ∀ (cv : CV) (blks : List (MDBlock B L)), (mdFoldM a cv blks).IsQueryBounded blks.length
  | cv, [] => .pure cv 0
  | cv, blk :: blks => by
    unfold mdFoldM
    simpa [Nat.add_comm] using (IsQueryBounded.query (a, (cv, blk))).bind fun cv' =>
      isQueryBounded_mdFoldM a cv' blks

/-- Running `mdFoldM` against a fixed oracle `H` deterministically returns `mdFold`. -/
@[simp] public theorem run_mdFoldM (H : OracleDom Salt CV B L → CV) (a : Salt) :
    ∀ (cv : CV) (blks : List (MDBlock B L)),
      (mdFoldM a cv blks).run (fun q => pure (H q)) = pure (mdFold H a cv blks)
  | cv, [] => by simp [mdFoldM]
  | cv, blk :: blks => by
    simp [mdFoldM, mdFold, saltedMDCompress, run_bind, run_query, run_mdFoldM H a]

/-- `saltedMDEvalM` makes at most `m.val.length + 1` oracle queries. -/
public theorem isQueryBounded_saltedMDEvalM (a : Salt) (iv : CV) (m : MDMsg B L) :
    (saltedMDEvalM a iv m).IsQueryBounded (m.val.length + 1) := by
  simpa [saltedMDEvalM, saltedMDPad_length] using isQueryBounded_mdFoldM a iv (saltedMDPad m)

/-- `saltedMDEvalM` makes at most `L + 1` oracle queries for every `m : MDMsg B L`. -/
public theorem isQueryBounded_saltedMDEvalM_le (a : Salt) (iv : CV) (m : MDMsg B L) :
    (saltedMDEvalM a iv m).IsQueryBounded (L + 1) :=
  (isQueryBounded_saltedMDEvalM a iv m).mono (Nat.add_le_add_right m.property 1)

/-- Running `saltedMDEvalM` against a fixed oracle `H` deterministically returns `saltedMDEval`. -/
@[simp] public theorem run_saltedMDEvalM (H : OracleDom Salt CV B L → CV) (a : Salt) (iv : CV)
    (m : MDMsg B L) :
    (saltedMDEvalM a iv m).run (fun q => pure (H q)) = pure (saltedMDEval H a iv m) := by
  simp [saltedMDEvalM, saltedMDEval]

/-! ### Collision, Keyed-PRF, and Prefix-Free MAC Experiments and Games -/

/-- Output record of a salted Merkle-Damgard collision adversary: two bounded messages. -/
public structure MDCollOutput (B : Type) (L : ℕ) where
  /-- First message. -/
  msg₁ : MDMsg B L
  /-- Second message. -/
  msg₂ : MDMsg B L

section Experiments

variable [Fintype Salt] [Nonempty Salt]

/-- Salted Merkle-Damgard collision experiment for fixed initial chaining value `iv`: sample a
uniform salt `a <- Salt`, run `B a`, evaluate both messages, and accept iff they differ and
collide. -/
@[expose] public noncomputable def saltedMDCollExp [DecidableEq B] [DecidableEq CV]
    (iv : CV) (L : ℕ)
    (B' : Salt → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) (MDCollOutput B L)) :
    ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let o ← B' a
  let h₁ ← saltedMDEvalM a iv o.msg₁
  let h₂ ← saltedMDEvalM a iv o.msg₂
  return decide (o.msg₁ ≠ o.msg₂ ∧ h₁ = h₂)

/-- `saltedMDCollExp` turns a `T`-query adversary into a `(T + 2 * (L + 1))`-query program. -/
public theorem isQueryBounded_saltedMDCollExp [DecidableEq B] [DecidableEq CV]
    (iv : CV) {L T : ℕ}
    {B' : Salt → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) (MDCollOutput B L)}
    (hB : ∀ a, (B' a).IsQueryBounded T) :
    (saltedMDCollExp iv L B').IsQueryBounded (T + 2 * (L + 1)) := by
  unfold saltedMDCollExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun o =>
      (isQueryBounded_saltedMDEvalM_le a iv o.msg₁).bind fun _ =>
        (isQueryBounded_saltedMDEvalM_le a iv o.msg₂).bind fun _ => .pure _ 0).mono (by omega)

/-- Real `q`-query secret-IV keyed PRF experiment for salted length-padded Merkle-Damgard. -/
@[expose] public noncomputable def saltedMDRealExp [Fintype CV] [Nonempty CV] (L q : ℕ)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) Bool :=
  AdaptivePRF.saltedPrfRealExperiment
    (saltedMDEvalM (Salt := Salt) (CV := CV) (B := B) (L := L)) q B'

/-- Ideal `q`-query PRF experiment sampling a uniform random function `rf : MDMsg B L -> CV`. -/
@[expose] public noncomputable def saltedMDIdealExp [Fintype CV] [Nonempty CV]
    [Fintype B] [DecidableEq B] (L q : ℕ)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) Bool :=
  AdaptivePRF.saltedPrfRandExperiment (D := OracleDom Salt CV B L) (R := CV) q B'

/-- Adaptive `q`-signing-query prefix-free EUF-CMA experiment for secret-IV salted
Merkle-Damgard. -/
@[expose] public noncomputable def saltedMDMacExp [Fintype CV] [Nonempty CV]
    [DecidableEq B] [DecidableEq CV] (L q : ℕ)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV)
        ((MDMsg B L × State) ⊕ (MDMsg B L × CV))) :
    ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) Bool :=
  AdaptivePRF.saltedMacExperiment
    (saltedMDEvalM (Salt := Salt) (CV := CV) (B := B) (L := L)) q B'

/-- `saltedMDRealExp L q` makes at most `(q + 1) * T + q * (L + 1)` oracle queries. -/
public theorem isQueryBounded_saltedMDRealExp [Fintype CV] [Nonempty CV] {L q T : ℕ}
    {B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)}
    (hB : ∀ c, (B' c).IsQueryBounded T) :
    (saltedMDRealExp L q B').IsQueryBounded ((q + 1) * T + q * (L + 1)) := by
  simpa [saltedMDRealExp, AdaptivePRF.saltedPrfRealExperiment] using
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      (IsQueryBounded.sample ($ᵗ CV)).bind fun k =>
        AdaptivePRF.isQueryBounded_saltedPrfLoop (cf := L + 1) a
          (isQueryBounded_saltedMDEvalM_le a k) hB q none

/-- `saltedMDIdealExp L q` makes at most `(q + 1) * T` oracle queries. -/
public theorem isQueryBounded_saltedMDIdealExp [Fintype CV] [Nonempty CV]
    [Fintype B] [DecidableEq B] {L q T : ℕ}
    {B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)}
    (hB : ∀ c, (B' c).IsQueryBounded T) :
    (saltedMDIdealExp L q B').IsQueryBounded ((q + 1) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (MDMsg B L → CV))).bind fun rf =>
      AdaptivePRF.isQueryBounded_saltedPrfLoop (cf := 0) a
        (fun m => .pure (rf m) 0) hB q none).mono ?_
  simp

/-- `saltedMDMacExp L q` makes at most `(q + 1) * (T + L + 1)` oracle queries. -/
public theorem isQueryBounded_saltedMDMacExp [Fintype CV] [Nonempty CV]
    [DecidableEq B] [DecidableEq CV] {L q T : ℕ}
    {B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV)
        ((MDMsg B L × State) ⊕ (MDMsg B L × CV))}
    (hB : ∀ c, (B' c).IsQueryBounded T) :
    (saltedMDMacExp L q B').IsQueryBounded ((q + 1) * (T + L + 1)) := by
  have heq : (q + 1) * (T + (L + 1)) = (q + 1) * (T + L + 1) := by ring
  simpa [saltedMDMacExp, AdaptivePRF.saltedMacExperiment, heq] using
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      (IsQueryBounded.sample ($ᵗ CV)).bind fun k =>
        AdaptivePRF.isQueryBounded_saltedMacLoop (cf := L + 1) a
          (isQueryBounded_saltedMDEvalM_le a k) hB q [] none

section Games

variable [DecidableEq Salt] [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] [DecidableEq B]

/-- The `AI-ROM` salted Merkle-Damgard collision game. -/
@[expose] public noncomputable def saltedMDCollGame {S : ℕ} (iv : CV) (L : ℕ)
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S Salt (MDCollOutput B L)) : Game :=
  airomGame (saltedMDCollExp iv L) A

/-- The `AI-ROM` real secret-IV salted Merkle-Damgard PRF game. -/
@[expose] public noncomputable def saltedMDRealGame {S : ℕ} (L q : ℕ)
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S
      (Salt × Option (State × CV)) ((MDMsg B L × State) ⊕ Bool)) : Game :=
  airomGame (saltedMDRealExp L q) A

/-- The `AI-ROM` ideal random-function PRF game for salted Merkle-Damgard. -/
@[expose] public noncomputable def saltedMDIdealGame {S : ℕ} (L q : ℕ)
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S
      (Salt × Option (State × CV)) ((MDMsg B L × State) ⊕ Bool)) : Game :=
  airomGame (saltedMDIdealExp L q) A

/-- The `AI-ROM` prefix-free EUF-CMA game for secret-IV salted Merkle-Damgard. -/
@[expose] public noncomputable def saltedMDMacGame {S : ℕ} (L q : ℕ)
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S
      (Salt × Option (State × CV)) ((MDMsg B L × State) ⊕ (MDMsg B L × CV))) : Game :=
  airomGame (saltedMDMacExp L q) A

/-- With zero PRF queries (`q = 0`), real and ideal `AI-ROM` salted Merkle-Damgard PRF games are
identical. -/
public theorem saltedMD_prf_advantage_eq_zero_of_queries_zero {S L : ℕ}
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S
      (Salt × Option (State × CV)) ((MDMsg B L × State) ⊕ Bool)) :
    Game.advantage (saltedMDRealGame L 0 A) (saltedMDIdealGame L 0 A) = 0 := by
  have heq : saltedMDRealGame L 0 A = saltedMDIdealGame L 0 A := by
    simp only [saltedMDRealGame, saltedMDIdealGame, airomGame, saltedMDRealExp,
      saltedMDIdealExp, AdaptivePRF.saltedPrfRealExperiment, AdaptivePRF.saltedPrfRandExperiment,
      AdaptivePRF.saltedPrfLoop, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.bind_const]
  rw [heq, Game.advantage_self]

end Games

end Experiments

end Cslib.Crypto.AIROM.SaltedMD
