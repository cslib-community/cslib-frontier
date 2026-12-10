/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.PCP.NP
public import CslibFrontier.Computability.Complexity.Classes.PCP.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.BinaryQueryCover
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr

/-!
# The effective length of PCP proofs

A PCP verifier of query complexity `q` and randomness complexity `r` examines, on a fixed input,
at most `(2 ^ q - 1) * 2 ^ r ≤ 2 ^ (q + r)` locations of its proof oracle over all its coin
sequences and all answers it may receive; a non-adaptive verifier examines at most `2 ^ r · q`
[Goldreich, Exercise 9.15][Goldreich2007DraftR5].

## Statement-to-source mapping

Goldreich's adaptive verifier is a probabilistic oracle machine that may choose each query from
its private coins and the answers to earlier queries. In this library's adaptive proof-oracle
model (`CslibFrontier/Computability/Complexity/Classes/PCP/Oracle.lean`), a verifier on encoded
instances `enc : α ↪ List Bool` is a family `V : α → WordOracleComp Unit Bool` interacting with
a bit-valued proof `π : List Bool → Bool` through `Prover.ofProof π`. When `V a` draws at most
`r (enc a).length` fair coins (`unifSpec 1`) and makes at most `q (enc a).length` external queries
(in any adaptively interleaved order), `Cslib.Complexity.exists_proofLocations_adaptive` produces
a finite set `S : Finset (List Bool)` of proof addresses of size at most
`(2 ^ q (enc a).length - 1) * 2 ^ r (enc a).length` (hence `≤ 2 ^ (q n + r n)`)
such that:

* against every proof `π : List Bool → Bool`, every address queried on every supported execution
  belongs to `S`; and
* any two proofs `π₁, π₂` agreeing on `S` yield the same acceptance probability
  `acceptProb (V a) (Prover.ofProof π₁) = acceptProb (V a) (Prover.ofProof π₂)`.

The library's `Cslib.Complexity.PCPVerifier` is non-adaptive: the list of queried locations is a
function of the input and the random string. For them the bound
(`Cslib.Complexity.IsPCPVerifier.card_toFinset_queryTable_le`) counts the distinct locations in
`PCPVerifier.queryTable`, which lists the locations queried on all random strings of the right
length (`PCPVerifier.mem_queryTable`). The randomness and query bounds of `IsPCPVerifier` are the
functions `r` and `q` of the encoded length `n` of the instance.

## Main results

* `Cslib.Complexity.exists_proofLocations_adaptive`: an adaptive proof-oracle verifier using at
  most `r(n)` fair coins and `q(n)` queries on instances of encoded length `n` examines at most
  `(2 ^ q(n) - 1) * 2 ^ r(n) ≤ 2 ^ (q(n) + r(n))` distinct proof locations across all coins and
  all bit-valued proofs, and its acceptance probability depends only on the proof on that set.
* `Cslib.Complexity.IsPCPVerifier.card_toFinset_queryTable_le`: a non-adaptive verifier examines at
  most `2 ^ r(n) · q(n)` locations on an instance of encoded length `n`.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft of April 2007,
  Exercise 9.15][Goldreich2007DraftR5]
-/

public section

namespace Cslib

namespace Complexity

open Cslib.Probability

variable {α : Type} {enc : α ↪ List Bool} {r q : ℕ → ℕ} {V : PCPVerifier α} {A : Set α}

/-- Specialize a word-oracle computation against `Unit` to one-bit proof replies (`b ↦ [b]`),
matching `Prover.ofProof π`. -/
private def restrictToBitProof {β : Type} :
    WordOracleComp Unit β → ProbOracleComp (fun _ : List Bool => Bool) β
  | .pure a => .pure a
  | .liftBind (.inl n) cont => .liftBind (.inl n) fun c => restrictToBitProof (cont c)
  | .liftBind (.inr ((), addr)) cont =>
      .liftBind (.inr addr) fun b => restrictToBitProof (cont [b])

private theorem isCostBounded_restrictToBitProof {β : Type}
    {cL : ℕ → ℕ} {cR : List Bool → ℕ} {n : ℕ} {prog : WordOracleComp Unit β}
    (h : OracleComp.IsCostBounded (Sum.elim cL (fun p => cR p.2)) prog n) :
    OracleComp.IsCostBounded (Sum.elim cL cR) (restrictToBitProof prog) n := by
  induction prog generalizing n with
  | pure a => exact .pure a n
  | liftBind req cont ih =>
    rw [OracleComp.IsCostBounded.liftBind_iff] at h
    cases req with
    | inl k =>
      exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨h.1, fun c => ih c (h.2 c)⟩
    | inr req =>
      rcases req with ⟨⟨⟩, addr⟩
      exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨h.1, fun b => ih [b] (h.2 [b])⟩

private noncomputable def bitProofOracle (π : List Bool → Bool) :
    List Bool → StateT Unit PMF Bool :=
  fun addr _ => PMF.pure (π addr, ())

private def mapBitEntry :
    ((_ : List Bool) × Bool) → ((_ : Unit × List Bool) × List Bool)
  | ⟨addr, b⟩ => ⟨((), addr), [b]⟩

private theorem runWith_liftBind {Q β S : Type} {sp : Q → Type}
    (o : (q : Q) → StateT S PMF (sp q))
    (req : ℕ ⊕ Q) (k : probOracleSpec sp req → ProbOracleComp sp β) (st : S) :
    ProbOracleComp.runWith o (PFunctor.FreeM.liftBind req k) st =
      ((OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o req).run st) >>=
        fun x => ProbOracleComp.runWith o (k x.1) x.2 := rfl

private theorem runWith_ofProof_eq_restrictToBitProof {β : Type}
    (prog : WordOracleComp Unit β) (π : List Bool → Bool) (s : Unit) :
    ProbOracleComp.runWith (Prover.ofProof π).respond prog s =
      ProbOracleComp.runWith (bitProofOracle π) (restrictToBitProof prog) s := by
  induction prog generalizing s with
  | pure a => rfl
  | liftBind req cont ih =>
    cases req with
    | inl n =>
      rw [restrictToBitProof, runWith_liftBind, runWith_liftBind]
      simp only [OracleComp.sumHandler, StateT.run_lift, bind_assoc, pure_bind]
      exact congrArg ((ProbComp.unifOracle n).bind) (funext fun c => ih c s)
    | inr req =>
      rcases req with ⟨⟨⟩, addr⟩
      cases s
      rw [restrictToBitProof, runWith_liftBind, runWith_liftBind]
      simp only [OracleComp.sumHandler, Prover.ofProof, bitProofOracle, StateT.run]
      change (PMF.pure ([π addr], ())).bind _ = (PMF.pure (π addr, ())).bind _
      rw [PMF.pure_bind, PMF.pure_bind]
      exact ih [π addr] ()

private theorem runWith_withTranscript_ofProof_eq {β : Type}
    (prog : WordOracleComp Unit β) (π : List Bool → Bool)
    (tr : OracleComp.Transcript (fun _ : List Bool => Bool)) :
    ProbOracleComp.runWith (OracleComp.withTranscript (Prover.ofProof π).respond)
        prog ((), tr.map mapBitEntry) =
      (ProbOracleComp.runWith (OracleComp.withTranscript (bitProofOracle π))
        (restrictToBitProof prog) ((), tr)).map
        fun (res, s, log) => (res, s, log.map mapBitEntry) := by
  induction prog generalizing tr with
  | pure a =>
    simp [restrictToBitProof, ProbOracleComp.runWith_pure]
  | liftBind req cont ih =>
    cases req with
    | inl n =>
      rw [restrictToBitProof, runWith_liftBind, runWith_liftBind]
      simp only [OracleComp.sumHandler, StateT.run_lift, bind_assoc, pure_bind]
      change (ProbComp.unifOracle n).bind _ = ((ProbComp.unifOracle n).bind _).map _
      rw [PMF.map_bind]
      exact congrArg ((ProbComp.unifOracle n).bind) (funext fun c => ih c tr)
    | inr req =>
      rcases req with ⟨⟨⟩, addr⟩
      have hcons :
          (⟨((), addr), [π addr]⟩ :: tr.map mapBitEntry :
            OracleComp.Transcript (fun _ : Unit × List Bool => List Bool)) =
            (⟨addr, π addr⟩ :: tr).map mapBitEntry := rfl
      rw [restrictToBitProof, runWith_liftBind, runWith_liftBind]
      simp only [OracleComp.sumHandler, OracleComp.withTranscript, Prover.ofProof, bitProofOracle,
        StateT.run, PMF.pure_map, hcons]
      change (PMF.pure _).bind _ = ((PMF.pure _).bind _).map _
      rw [PMF.pure_bind, PMF.pure_bind]
      exact ih [π addr] (⟨addr, π addr⟩ :: tr)

/-- **The effective length of adaptive PCP proofs**
[Goldreich, Exercise 9.15][Goldreich2007DraftR5]: an adaptive proof-oracle verifier
`V : α → WordOracleComp Unit Bool` using at most `r n` fair coins (`unifSpec 1`) and `q n`
queries on instances of encoded length `n` examines, over all its coin sequences and all
bit-valued proof oracles `Prover.ofProof π`, at most `(2 ^ q(n) - 1) * 2 ^ r(n)` distinct
locations (and in particular at most `2 ^ (q(n) + r(n))`), and its acceptance probability depends
only on the proof's values on that finite set. -/
theorem exists_proofLocations_adaptive (V : α → WordOracleComp Unit Bool)
    (hcoins : ∀ a, OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      (V a) (r (enc a).length))
    (hbinary : ∀ a, OracleComp.QueriesSatisfy (Sum.elim (· = 1) (fun _ => True)) (V a))
    (hqueries : ∀ a, (V a).IsQueryBounded (q (enc a).length)) (a : α) :
    ∃ S : Finset (List Bool),
      S.card ≤ (2 ^ q (enc a).length - 1) * 2 ^ r (enc a).length ∧
      (∀ (π : List Bool → Bool) (res : Bool)
          (log : OracleComp.Transcript (fun _ : Unit × List Bool => List Bool)),
        (res, (), log) ∈ (ProbOracleComp.runWith
          (OracleComp.withTranscript (Prover.ofProof π).respond) (V a) ((), [])).support →
        ∀ addr reply, ⟨((), addr), reply⟩ ∈ log → addr ∈ S) ∧
      (∀ π₁ π₂ : List Bool → Bool, (∀ addr ∈ S, π₁ addr = π₂ addr) →
        acceptProb (V a) (Prover.ofProof π₁) = acceptProb (V a) (Prover.ofProof π₂)) := by
  have hcoins' := isCostBounded_restrictToBitProof (cL := fun _ => 1) (cR := fun _ => 0) (hcoins a)
  have hbinary' : OracleComp.QueriesSatisfy (Sum.elim (· = 1) (fun _ => True))
      (restrictToBitProof (V a)) := by
    have h0 : OracleComp.IsCostBounded
        (Sum.elim (fun k => if k = 1 then 0 else 1) (fun _ => 0)) (V a) 0 :=
      (hbinary a).of_le fun q => by
        cases q with
        | inl k => by_cases hk : k = 1 <;> simp [hk]
        | inr _ => simp
    exact (isCostBounded_restrictToBitProof
      (cL := fun k => if k = 1 then 0 else 1) (cR := fun _ => 0) h0).of_le fun q => by
        cases q with
        | inl k => by_cases hk : k = 1 <;> simp [hk]
        | inr _ => simp
  have hqueries' : (restrictToBitProof (V a)).IsQueryBounded (q (enc a).length) :=
    isCostBounded_restrictToBitProof (cL := fun _ => 0) (cR := fun _ => 1) (hqueries a)
  obtain ⟨S, hcard, hsat⟩ :=
    ProbOracleComp.exists_finset_query_cover_of_binary hcoins' hbinary' hqueries'
  refine ⟨S, hcard, ?_, ?_⟩
  · intro π res log hmem
    have htr := runWith_withTranscript_ofProof_eq (V a) π []
    simp only [List.map_nil] at htr
    rw [htr, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨res', s', log'⟩, hlog', hEq⟩ := hmem
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨_, _, rfl⟩
    have hall := hsat.forall_mem_transcript (bitProofOracle π) hlog'
    intro addr reply hentry
    obtain ⟨⟨addr', b'⟩, he', hmap⟩ := List.mem_map.mp hentry
    simp only [mapBitEntry, Sigma.mk.inj_iff, Prod.mk.injEq, true_and] at hmap
    exact hmap.1 ▸ hall ⟨addr', b'⟩ he'
  · intro π₁ π₂ hagree
    have hrun :
        (Prover.ofProof π₁).run (V a) () = (Prover.ofProof π₂).run (V a) () := by
      change ProbOracleComp.runWith (Prover.ofProof π₁).respond (V a) () =
        ProbOracleComp.runWith (Prover.ofProof π₂).respond (V a) ()
      rw [runWith_ofProof_eq_restrictToBitProof, runWith_ofProof_eq_restrictToBitProof,
        ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
      have hinterp := OracleComp.QueriesSatisfy.interpret_congr hsat
        (handler := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (bitProofOracle π₁))
        (handler' := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (bitProofOracle π₂))
        (fun req hreq => by
          cases req with
          | inl _ => rfl
          | inr addr =>
            change bitProofOracle π₁ addr = bitProofOracle π₂ addr
            funext _
            simp [bitProofOracle, hagree addr hreq])
      exact congrArg (fun m => m.run ()) hinterp
    simp only [acceptProb, Prover.ofProof, hrun]

/-- **The effective length of non-adaptive PCP proofs**
[Goldreich, Exercise 9.15][Goldreich2007DraftR5]: a non-adaptive verifier using at most `r n`
random bits and `q n` queries on instances of encoded length `n` examines, over all its random
strings, at most `2 ^ r(n) · q(n)` distinct locations of the proof. -/
theorem IsPCPVerifier.card_toFinset_queryTable_le (h : IsPCPVerifier enc r q V A) (a : α) :
    (V.queryTable a).toFinset.card ≤ 2 ^ r (enc a).length * q (enc a).length := by
  have hsum : (V.queryTable a).length ≤ 2 ^ V.coins a * q (enc a).length := by
    rw [PCPVerifier.queryTable, List.length_flatMap]
    -- every random string of the enumeration contributes at most `q n` queries
    refine (List.sum_le_length_nsmul (n := q (enc a).length) _ fun m hm => ?_).trans_eq
      (by simp)
    obtain ⟨word, hword, rfl⟩ := List.mem_map.mp hm
    exact h.length_queries_le a word (BitString.mem_enumList.mp hword)
  exact (List.toFinset_card_le _).trans (hsum.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos (h.coins_le a))))

end Complexity

end Cslib
