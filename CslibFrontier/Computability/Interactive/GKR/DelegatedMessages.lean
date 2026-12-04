/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.DelegatedLine
public import CslibFrontier.Computability.Complexity.Classes.IP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Bind

/-!
# Multiplexing delegated line queries with ordinary GKR messages

Every delegated request carries the equation and a request for its stateless honest prover.
The initial delimiter encodes a noncanonical binary natural, and the final bit is false.
This makes these requests distinguishable from both kinds of GKR challenge and from a
request for the next prover polynomial.
-/

public section

namespace Cslib.Interactive.GKR

open Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

variable {I : Type} (encI : I ↪ List Bool)

namespace LineEquation

/-- A delegated request. The absence of a payload asks the prover whether it endorses the
equation. A present payload is one of the subprotocol's ordinary word requests. -/
def requestWord (q : LineEquation I) (msg : Option (List Bool)) : List Bool :=
  delimit [false] ++ encProd (encLineEquation I encI) (encSilentOption encBits) (q, msg) ++ [false]

theorem requestWord_injective : Function.Injective
    (fun x : LineEquation I × Option (List Bool) => requestWord encI x.1 x.2) := by
  intro a b h
  simpa only [requestWord, List.append_cancel_right_eq, List.append_cancel_left_eq,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.eta] using h

private theorem last_bits_ne_false (n : ℕ) : n.bits.getLast? ≠ some false := by
  have h := List.rdropWhile_eq_self_iff.mp
    ((bits_ofBits n.bits).symm.trans (congrArg Nat.bits (Nat.foldr_bit_bits n)))
  by_cases hn : n.bits = []
  · simp [hn]
  · simpa [List.getLast?_eq_some_getLast hn] using h hn

theorem requestWord_ne_encNat (q : LineEquation I) (msg : Option (List Bool)) (n : ℕ) :
    requestWord encI q msg ≠ encNat n := by
  intro h
  apply last_bits_ne_false n
  simpa only [requestWord, encNat_apply, List.getLast?_concat] using
    (congrArg List.getLast? h).symm

theorem requestWord_ne_encNatList (q : LineEquation I) (msg : Option (List Bool)) (ns : List ℕ) :
    requestWord encI q msg ≠ encNatList ns := by
  intro h
  cases ns with
  | nil => simp [requestWord] at h
  | cons n ns =>
    change (delimit [false] ++ _) ++ [false] = delimit n.bits ++ encNatList ns at h
    rw [List.append_assoc] at h
    have heq := (delimit_append_inj h).1
    exact last_bits_ne_false n (by rw [← heq]; rfl)

open ComputableInPolyTime in
private theorem requestWord_pt {α : Type} {enc : α ↪ List Bool} {q : α → LineEquation I}
    {msg : α → Option (List Bool)} (hq : ComputableInPolyTime q enc (encLineEquation I encI))
    (hm : ComputableInPolyTime msg enc (encSilentOption encBits)) :
    ComputableInPolyTime (fun a => requestWord encI (q a) (msg a)) enc encBits := by
  unfold requestWord
  exact bitsAppend (bitsAppend (const _) (hq.prod hm).encoding_comp) (const [false])

/-- Forward a verifier request to the line prover and read its bounded reply. -/
private noncomputable def queryMsg (q : LineEquation I) (lim : ℕ) (msg : Unit × List Bool) :
    WordOracleComp Unit (List Bool) :=
  List.take lim <$> ProbOracleComp.query ((), requestWord encI q (some msg.2))

/-- Ask for an endorsement bit, then run the amplified verifier with each request identified by
the equation. An honest prover can decline a false claim before the subprotocol starts. -/
noncomputable def withMessages (V : LineEquation I → WordOracleComp Unit Bool)
    (limit : LineEquation I → ℕ) (q : LineEquation I) : WordOracleComp Unit Bool := do
  let endorsement ← List.take 1 <$> ProbOracleComp.query ((), requestWord encI q none)
  if endorsement = [true] then
    ProbOracleComp.simulate (queryMsg encI q (limit q)) (V q)
  else
    pure false

open ComputableInPolyTime in
theorem isOraclePPTOn_withMessages {V : LineEquation I → WordOracleComp Unit Bool}
    {limit : LineEquation I → ℕ} (hV : IsOraclePPTOn (encLineEquation I encI) encBool V)
    (hl : ComputableInPolyTime limit (encLineEquation I encI) encUnary) :
    IsOraclePPTOn (encLineEquation I encI) encBool (withMessages encI V limit) := by
  let eqEnc := encLineEquation I encI
  let src := encProd eqEnc (encProd (encFinEnum Unit) encBits)
  have hsend : IsOraclePPTOn src encBits
      (fun p : LineEquation I × (Unit × List Bool) => queryMsg encI p.1 (limit p.1) p.2) := by
    apply IsOraclePPTOn.query_take
    · apply requestWord_pt
      · exact fst _ _
      · dsimp only [src]
        fun_prop
    · exact hl.comp (fst _ _)
  have hbody : IsOraclePPTOn eqEnc encBool
      (fun q => ProbOracleComp.simulate (queryMsg encI q (limit q)) (V q)) := by
    simpa only [eqEnc, id_eq, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret] using
      hV.interpret_preprocess_open' (operationEncoding := encFinEnum Unit) (prepare := id)
        (resources := fun q _ => limit q) id' hsend (hl.comp (fst _ _)) (by
          intro a req answer h
          obtain ⟨reply, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
          exact List.length_take_le _ _)
  have hendorse : IsOraclePPTOn eqEnc encBits
      (fun q => List.take 1 <$> ProbOracleComp.query ((), requestWord encI q none)) :=
    IsOraclePPTOn.query_take () (requestWord_pt encI id' (const none)) (const 1)
  apply hendorse.bind_with
  simpa only [decide_eq_true_eq] using IsOraclePPTOn.cond
    (decide_eq' (snd eqEnc encBits) (const [true]))
    (hbody.preprocess (fst _ _)) ((const false).isOraclePPTOn)

/-- Framing preserves soundness, including for a prover which changes its state when asked
whether it endorses the equation. -/
theorem withMessages_sound {V : LineEquation I → WordOracleComp Unit Bool}
    (limit : LineEquation I → ℕ) (q : LineEquation I) (δ : ℝ≥0∞)
    (hs : ∀ P, acceptProb (V q) P ≤ δ) (P : Complexity.Prover Unit) :
    acceptProb (withMessages encI V limit q) P ≤ δ := by
  rw [acceptProb, withMessages, Prover.run_bind, PMF.map_bind, PMF.bind_apply]
  apply Probability.PMF.tsum_mul_le_of_forall_le
  intro a
  by_cases ha : a.1 = [true]
  · simp only [ha, ↓reduceIte]
    let child : Complexity.Prover Unit := { P with
      init := a.2
      respond := fun r => ProbOracleComp.runWith P.respond (queryMsg encI q (limit q) r) }
    simpa only [acceptProb, child, Prover.run_eq_runWith, ProbOracleComp.runWith_simulate] using
      hs child
  · simp [ha]

open Classical in
/-- The message handler used by the combined prover. -/
noncomputable def combinedRespond (C : I → LayeredCircuit)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit) :
    Unit × List Bool → StateT P.State PMF (List Bool) := fun (op, word) s =>
  if h : ∃ a : LineEquation I × Option (List Bool), requestWord encI a.1 a.2 = word then
    let (q, msg) := h.choose
    PMF.pure (msg.elim [decide (q.Correct C)] (answer q), s)
  else P.respond (op, word) s

/-- Use the original prover for GKR exchanges. Answer each framed request using its own
equation, leaving the outer prover state unchanged. -/
noncomputable abbrev combinedProver (C : I → LayeredCircuit)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit) :
    Complexity.Prover Unit :=
  { P with respond := combinedRespond encI C answer P }

open Classical in
theorem combinedProver_request (C : I → LayeredCircuit)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit)
    (q : LineEquation I) (msg : Option (List Bool)) (s : P.State) :
    combinedRespond encI C answer P ((), requestWord encI q msg) s =
      PMF.pure (msg.elim [decide (q.Correct C)] (answer q), s) := by
  have h : ∃ a : LineEquation I × Option (List Bool), requestWord encI a.1 a.2 =
      requestWord encI q msg := ⟨(q, msg), rfl⟩
  have heq : h.choose = (q, msg) := requestWord_injective encI h.choose_spec
  simp [combinedRespond, h, heq]

theorem combinedProver_ordinary (C : I → LayeredCircuit)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit) (w : List Bool)
    (hw : (∃ n, encNat n = w) ∨ ∃ ns, encNatList ns = w) (s : P.State) :
    combinedRespond encI C answer P ((), w) s = P.respond ((), w) s := by
  have h : ¬ ∃ a : LineEquation I × Option (List Bool), requestWord encI a.1 a.2 = w := by
    rintro ⟨a, ha⟩
    obtain ⟨n, rfl⟩ | ⟨ns, rfl⟩ := hw
    · exact requestWord_ne_encNat encI _ _ _ ha
    · exact requestWord_ne_encNatList encI _ _ _ ha
  simp [combinedRespond, h]

open Classical in
/-- A line check run against the combined prover returns the truth value of the equation with
certainty, while leaving the outer state untouched. -/
theorem combinedProver_withMessages (C : I → LayeredCircuit)
    (V : LineEquation I → WordOracleComp Unit Bool)
    (answer : LineEquation I → List Bool → List Bool)
    (limit : LineEquation I → ℕ) (hb : ∀ q m, (answer q m).length ≤ limit q)
    (hc : ∀ q, q.Correct C → acceptProb (V q) (Prover.stateless fun r => answer q r.2) = 1)
    (P : Complexity.Prover Unit) (q : LineEquation I) (s : P.State) :
    (combinedProver encI C answer P).run (withMessages encI V limit q) s =
      PMF.pure (decide (q.Correct C), s) := by
  let P' := combinedProver encI C answer P
  change P'.run _ s = _
  rw [withMessages, Prover.run_bind, Prover.run_map, Prover.run_query]
  simp only [StateT.run, P', combinedProver_request, Option.elim_none, PMF.pure_map, Prod.map,
    id_eq, PMF.pure_bind, List.take_succ_cons, List.take_zero]
  by_cases h : q.Correct C
  · simp only [h, decide_true, ↓reduceIte, Prover.run_eq_runWith, ProbOracleComp.runWith_simulate]
    have hresp : (fun r => ProbOracleComp.runWith P'.respond (queryMsg encI q (limit q) r)) =
        fun (r : Unit × List Bool) (s' : P.State) => PMF.pure (answer q r.2, s') := by
      funext r s'
      simp only [P', queryMsg, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        combinedProver_request, Option.elim_some, PMF.pure_map, Prod.map, id_eq,
        List.take_of_length_le (hb q r.2)]
    change ProbOracleComp.runWith
      (fun r => ProbOracleComp.runWith P'.respond (queryMsg encI q (limit q) r)) (V q) s = _
    rw [hresp, ProbOracleComp.runWith_pure_state]
    let μ := OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
      (fun r : Unit × List Bool => PMF.pure (answer q r.2))) (V q)
    have hwin : μ true = 1 := by
      have hh := hc q h
      simp only [acceptProb, Prover.stateless, Prover.run_eq_runWith,
        ProbOracleComp.runWith_pure_state, PMF.map_comp, Function.comp_def] at hh
      change (μ.map id) true = 1 at hh
      simpa only [PMF.map_id] using hh
    have hsupp := (PMF.apply_eq_one_iff μ true).1 hwin
    apply Probability.PMF.map_eq_pure_iff.mpr
    intro b hmem
    have : b = true := (show b ∈ ({true} : Set Bool) from hsupp ▸ hmem)
    simp [this]
  · simp [h]

end LineEquation
end Cslib.Interactive.GKR
