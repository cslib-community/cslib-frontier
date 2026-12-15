/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.FiniteBase

/-!
# Bounds and word ports over fixed finite types

## Main definitions

`fixedFiniteWordPort` represents queries and replies by their finite ranks.

## Main results

* `Cslib.OracleComp.exists_queryBound_of_finiteReplies` bounds a fixed oracle program.
* `QMachine.exists_uniform_isBounded_of_finite` bounds a fixed finite family of machines
  with finite states, exported requests, and imported replies.
-/

public noncomputable section

namespace Cslib.OracleComp

/-- A fixed oracle program with finite answer types has a finite worst-case call bound. -/
theorem exists_queryBound_of_finiteReplies {ι α : Type} {S : ι → Type}
    [∀ q, Finite (S q)] (prog : OracleComp S α) :
    ∃ t, IsQueryBounded prog t := by
  induction prog using OracleComp.induction with
  | pure a => exact ⟨0, IsCostBounded.pure a 0⟩
  | query_bind q cont ih =>
    classical
    let _ := Fintype.ofFinite (S q)
    choose t ht using ih
    let bound := Finset.univ.sup t
    exact ⟨bound + 1, IsCostBounded.liftBind q cont bound
      (fun a => (ht a).mono (Finset.le_sup (Finset.mem_univ a)))⟩

end Cslib.OracleComp

namespace Cslib.Crypto.Protocols.UC

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-- A word interface over fixed finite queries and replies has a fixed encoded reply bound. -/
theorem WordInterface.exists_finite_reply_bound {ι : Type} {S : ι → Type}
    [Finite ι] [∀ q, Finite (S q)] (W : WordInterface S) :
    ∃ L : ℕ, ∀ q r, (W.reply q r).length ≤ L := by
  classical
  let _ := Fintype.ofFinite (Σ q, S q)
  let len (qr : Σ q, S q) := (W.reply qr.1 qr.2).length
  exact ⟨Finset.univ.sup len, fun q r => Finset.le_sup (f := len) (Finset.mem_univ ⟨q, r⟩)⟩

namespace Quantum

/-- Replies to single gates and measurements are finite for each arity. Imported replies
are finite by hypothesis. -/
instance instFiniteQPorts {O ι : Type} {LI I : ι → Type}
    [∀ i, Finite (I i)] (q : QOp O ⊕ (Σ i, LI i ↪ O)) : Finite (QPorts O LI I q) := by
  rcases q with ⟨k, _, gate⟩ | ⟨q, _⟩
  · cases gate
    · exact inferInstanceAs (Finite Unit)
    · exact inferInstanceAs (Finite (Fin k → Bool))
  · exact inferInstanceAs (Finite (I q))

/-- The private draw at each node also has a finite set of answers. -/
instance instFiniteProbQPorts {O ι : Type} {LI I : ι → Type} [∀ i, Finite (I i)]
    (q : ℕ ⊕ (QOp O ⊕ (Σ i, LI i ↪ O))) : Finite (probOracleSpec (QPorts O LI I) q) := by
  cases q with
  | inl n => exact inferInstanceAs (Finite (Fin (n + 1)))
  | inr q => exact inferInstanceAs (Finite (QPorts O LI I q))

/-- Every fixed finite controller has one worst-case bound for its initial sampler and for all
activations, including private samples, device operations and imported calls. -/
theorem QMachine.exists_isBounded_of_finite {O ιI ιE : Type} {LI I : ιI → Type} {LE E : ιE → Type}
    [Finite ιE] [∀ q, Finite (I q)] (M : QMachine O LI I LE E) [Finite M.State] :
    ∃ t : ℕ, M.IsBounded t := by
  classical
  let _ := Fintype.ofFinite (ιE × M.State)
  have hb (x : ιE × M.State) :
      ∃ t, OracleComp.IsQueryBounded ((M.handle x.1).run x.2) t := by
    exact OracleComp.exists_queryBound_of_finiteReplies _
  choose t ht using hb
  obtain ⟨s, hs⟩ := OracleComp.exists_queryBound_of_finiteReplies M.init
  let b := Finset.univ.sup t
  refine ⟨max s b, hs.mono (le_max_left _ _), fun q state => ?_⟩
  exact (ht (q, state)).mono (le_max_of_le_right (Finset.le_sup (Finset.mem_univ (q, state))))

/-- One bound works over any fixed finite family of controllers. -/
theorem QMachine.exists_uniform_isBounded_of_finite {T O ιI ιE : Type} {LI I : ιI → Type}
    {LE E : ιE → Type} [Finite T] [Finite ιE] [∀ q, Finite (I q)]
    (M : T → QMachine O LI I LE E) [∀ t, Finite (M t).State] :
    ∃ b : ℕ, ∀ t, (M t).IsBounded b := by
  classical
  let _ := Fintype.ofFinite T
  have hb t := QMachine.exists_isBounded_of_finite (M t)
  choose n hn using hb
  exact ⟨Finset.univ.sup n, fun t => (hn t).mono (Finset.le_sup (Finset.mem_univ t))⟩

/-- A finite nonempty query and reply type can use word decoders for their fixed finite ranks.
The width depends on the fixed types. Compact bit layouts can use their own word port instead. -/
def fixedFiniteWordPort (Q R : Type) [Finite Q] [Nonempty Q] [Finite R] [Nonempty R] : WordPort Q R
  where
  query := encFinite Q
  queryDecoder := fixedFiniteDecoder Q
  reply := encFinite R
  replyDecoder := fixedFiniteDecoder R

end Quantum
end Cslib.Crypto.Protocols.UC
