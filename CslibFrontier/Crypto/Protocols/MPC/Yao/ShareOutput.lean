/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Yao
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Share-output Yao two-party protocol in the oblivious-transfer hybrid model

A non-decoding variant of Yao's two-party protocol (`CslibFrontier.Crypto.Protocols.MPC.Yao`)
where the garbler withholds the output decoding bits and keeps the per-output-wire keys and
permutation bits as its local output share, while the evaluator outputs the active point-and-permute
wire labels produced by evaluating the garbled table. This is the exact Yao-share output interface
needed by ABY's garbled-circuit conversions (`A2Y`, `A2B`) in [DemmlerSchneiderZohner2015].

Party `0` (garbler) holds `x₀ : Fin n₀ → Bool` and party `1` (evaluator) holds `x₁ : Fin n₁ → Bool`.
The garbler samples uniform wire keys and permutation bits (`sampleGarblerCoins`), sends the garbled
table and the labels of its own input wires (`YaoShareMessage`, omitting `decoding`), and runs one
batched oblivious transfer `batchOTSpec n₁ (K × Bool)` delivering the evaluator's input labels.
Party `0` outputs `(outputKeys C c.key c.perm, outputDecoding C c.perm)` and party `1` outputs the
evaluated active output labels `yaoShareEval F tw M Y`.

* **Correctness** (`yaoShare_output_of_mem_support`): in every run, the evaluator's active output
  label on wire `o` is `(gKey o (y o), y o + gPerm o)` where `(gKey, gPerm)` is the garbler's
  output and `y = C.eval I (yaoInput x)`.
* **Privacy against the garbler** (`idealJoint_yaoShare_garbler`,
  `semiHonestAdvantage_yaoShare_garbler`): when `C.outputs` is injective, the simulator
  `yaoShareGarblerSim` samples fresh garbler coins and overrides the output wires to match the
  garbler's ideal output `(gKey, gPerm)`, reproducing the real joint distribution identically
  (advantage `0`).
* **Privacy against the evaluator** (`semiHonestAdvantage_yaoShare_evaluator_le`): when `tw` is
  injective and `C`'s output wires are pairwise distinct (`hOutInj`) and terminal (`hOutTerm`, never
  read by any gate), the simulator `yaoShareEvaluatorSim` samples uniform active wire labels and
  filler rows, overrides the output wires with the evaluator's active output labels `act`, and runs
  `Garbling.simulateWith` without seeing `y` or the inactive output keys. The joint semi-honest
  advantage of any distinguisher `D` is bounded by the sum of `n₀ + n₁ + C.size` PRF advantages via
  `Cslib.Crypto.Garbling.advantage_realShareGame_simShareGame_le`.

## Scope

Like `CslibFrontier.Crypto.Protocols.MPC.Yao`, this module works in the single-instance
batched-OT hybrid model (`batchOTWorld`): running time and asymptotic security parameters are not
tracked, and the oblivious transfer is an ideal oracle. Output-wire injectivity and terminality are
hypotheses on `C` (both are proved for the ABY ripple-carry adder circuits in
`CslibFrontier.Crypto.Protocols.MPC.ABY.RippleCircuit`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.YaoShareOut`, `Cslib.Crypto.Protocols.MPC.YaoShareMessage`,
  `Cslib.Crypto.Protocols.MPC.yaoShareSchedule`: types and schedule for share-output Yao.
* `Cslib.Crypto.Protocols.MPC.yaoShareFunctionality`: randomized ideal functionality sampling
  uniform output wire keys and permutation bits for `P₀` and delivering the active output labels
  for `C.eval I (yaoInput x)` to `P₁`.
* `Cslib.Crypto.Protocols.MPC.yaoShareProtocol`: share-output Yao protocol in `batchOTWorld`.
* `Cslib.Crypto.Protocols.MPC.yaoShareGarblerSim`,
  `Cslib.Crypto.Protocols.MPC.yaoShareEvaluatorSim`: semi-honest simulators.

## Main results

* `Cslib.Crypto.Protocols.MPC.yaoShare_output_of_mem_support`: output share validity.
* `Cslib.Crypto.Protocols.MPC.idealJoint_yaoShare_garbler`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_yaoShare_garbler`: perfect garbler privacy.
* `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_yaoShare_evaluator_le`: computational evaluator
  privacy bounded by PRF advantages of `Garbling.reductionWithOut`.

## References

* [A. C. Yao, *How to Generate and Exchange Secrets*][Yao1986]
* [Y. Lindell, B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Sections III–IV.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Circuits Cslib.Crypto.Garbling Probability

universe v

variable {σ : Signature.{v}} {n₀ n₁ m : ℕ} {K T : Type}

/-- The share-output types: party `0` (garbler) outputs the per-output-wire semantic keys and
permutation bits `(Fin m → Bool → K) × (Fin m → Bool)`, and party `1` (evaluator) outputs the
active output wire labels `Fin m → K × Bool`. -/
@[expose, reducible] def YaoShareOut (m : ℕ) (K : Type) : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type)
    ((Fin m → Bool → K) × (Fin m → Bool)) (fun _ => Fin m → K × Bool) i

/-- The garbler's message in share-output Yao: the garbled table and the labels of the garbler's
input bits, with no output decoding bits. -/
@[ext] structure YaoShareMessage (n₀ : ℕ) {n₁ m s : ℕ} (τ : Circuit.Topology (n₀ + n₁) m s)
    (K : Type) where
  /-- The garbled table. -/
  table : Row τ → K × Bool
  /-- The labels of the garbler's input bits. -/
  labels : Fin n₀ → K × Bool

/-- The schedule of share-output Yao: the garbler sends `YaoShareMessage`, then the parties run
one batched oblivious transfer for the evaluator's input labels. -/
@[expose, reducible] def yaoShareSchedule (C : Circuit σ (n₀ + n₁) m) (K : Type) :
    Schedule 2 (batchOTSpec n₁ (K × Bool)) :=
  [.message 0 1 (YaoShareMessage n₀ C.topology K),
    .oracle () (Function.Embedding.refl (Fin 2))]

/-- Build the garbler's share-output message from a garbled circuit and the garbler's input. -/
@[expose] def YaoShareMessage.ofGarbled {s : ℕ} {τ : Circuit.Topology (n₀ + n₁) m s}
    (G : Garbled τ K) (x₀ : Fin n₀ → Bool) : YaoShareMessage n₀ τ K where
  table := G.table
  labels := fun i => G.encoding (Fin.castAdd n₁ i) (x₀ i)

/-- The evaluator's share output: evaluate the garbled table on the garbler's and evaluator's input
labels without decoding the output colour bits. -/
@[expose] def yaoShareEval {s : ℕ} {τ : Circuit.Topology (n₀ + n₁) m s} [AddCommGroup K]
    (F : K → T → K × Bool) (tw : Slot τ → T) (M : YaoShareMessage n₀ τ K)
    (Y : Fin n₁ → K × Bool) : Fin m → K × Bool :=
  evaluate τ F tw M.table (Fin.append M.labels Y)

/-- The local state of each party after the oblivious transfer in share-output Yao. -/
@[expose, reducible] def YaoShareFinal (C : Circuit σ (n₀ + n₁) m) (K : Type) (i : Fin 2) : Type :=
  ((YaoIn n₀ n₁ i × YaoCoins C K i) ×
      (Round.message (spec := batchOTSpec n₁ (K × Bool)) 0 1
        (YaoShareMessage n₀ C.topology K)).Received i) ×
    (Round.oracle (spec := batchOTSpec n₁ (K × Bool)) ()
      (Function.Embedding.refl (Fin 2))).Received i

/-- Package output wire keys `gKey`, output permutation bits `gPerm`, and circuit output `y` into
the two-party `YaoShareOut` tuple. -/
@[expose] def yaoShareOutputs (gKey : Fin m → Bool → K) (gPerm : Fin m → Bool)
    (y : Fin m → Bool) : (i : Fin 2) → YaoShareOut m K i :=
  fun i => Fin.cases (motive := fun i => YaoShareOut m K i)
    (gKey, gPerm) (fun _ o => (gKey o (y o), y o + gPerm o)) i

/-- The randomized ideal functionality of share-output Yao: samples fresh uniform output wire keys
and permutation bits for `P₀` and delivers the corresponding active output labels for
`C.eval I (yaoInput x)` to `P₁`. -/
@[expose] noncomputable def yaoShareFunctionality [Fintype K] [Nonempty K]
    (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool) :
    Functionality 2 (YaoIn n₀ n₁) (YaoShareOut m K) :=
  fun x => do
    let gKey ← ProbComp.uniform (Fin m → Bool → K)
    let gPerm ← ProbComp.uniform (Fin m → Bool)
    return yaoShareOutputs gKey gPerm (C.eval I (yaoInput x))

/-- The evaluator's view in share-output Yao determined by a garbled-circuit view `V` (ignoring
`V.decoding`) and evaluator input `x₁`. -/
@[expose] def evaluatorShareView (C : Circuit σ (n₀ + n₁) m) (x₁ : Fin n₁ → Bool)
    (V : View C.topology K) :
    PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) 1 where
  input := x₁
  coins := ()
  received :=
    (fun _ => ⟨V.table, fun i => V.input (Fin.castAdd n₁ i)⟩,
      (fun s _ => Fin.cases (motive := fun s => (batchOTSpec n₁ (K × Bool)).Answer () s) ()
        (fun _ j => V.input (Fin.natAdd n₀ j)) s, ()))

/-- The garbler's view in share-output Yao: its input and coins; it receives nothing. -/
@[expose] def garblerShareView (C : Circuit σ (n₀ + n₁) m) (x₀ : Fin n₀ → Bool)
    (c : GarblerCoins C K) :
    PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) 0 where
  input := x₀
  coins := c
  received :=
    (fun h => absurd h (by decide),
      (fun s hs => Fin.cases (motive := fun s => s = 0 → (batchOTSpec n₁ (K × Bool)).Answer () s)
        (fun _ => ()) (fun j hj => absurd hj (Fin.succ_ne_zero j)) s hs, ()))

/-- Override a garbler coin sample on `C`'s output wires so that its output wire keys and
permutation bits match `(gKey, gPerm)`. -/
@[expose] noncomputable def overrideOutputCoins (C : Circuit σ (n₀ + n₁) m)
    (gKey : Fin m → Bool → K) (gPerm : Fin m → Bool) (c : GarblerCoins C K) :
    GarblerCoins C K where
  key wc :=
    Function.extend C.outputs (fun o b => gKey o (b + gPerm o)) (fun w b => c.key (w, b)) wc.1 wc.2
  perm := Function.extend C.outputs gPerm c.perm

/-- Override an active wire labelling on `C`'s output wires with the evaluator's output labels
`act`. -/
@[expose] noncomputable def overrideOutputLabels (C : Circuit σ (n₀ + n₁) m)
    (act : Fin m → K × Bool) (A : Wire (n₀ + n₁) C.size → K × Bool) :
    Wire (n₀ + n₁) C.size → K × Bool :=
  Function.extend C.outputs act A

/-- Simulator for a corrupted garbler in share-output Yao: samples fresh garbler coins and
overrides the output wires to match the garbler's ideal output `(gKey, gPerm)`. -/
@[expose] noncomputable def yaoShareGarblerSim (C : Circuit σ (n₀ + n₁) m) (K : Type)
    [Fintype K] [Nonempty K] :
    CoalitionSimulator (yaoShareSchedule C K) (YaoIn n₀ n₁) (YaoCoins C K) (YaoShareOut m K) {0} :=
  fun xI yI => do
    let c ← sampleGarblerCoins C K
    let out0 := yI ⟨0, Finset.mem_singleton_self 0⟩
    return singletonView
      (garblerShareView C (xI ⟨0, Finset.mem_singleton_self 0⟩)
        (overrideOutputCoins C out0.1 out0.2 c))

/-- Simulator for a corrupted evaluator in share-output Yao: samples uniform active labels `A` and
filler rows `R`, overrides `A` on `C`'s output wires with the evaluator's ideal output labels
`act`, and builds the simulated table and input labels without seeing `y` or the inactive output
keys. -/
@[expose] noncomputable def yaoShareEvaluatorSim [AddCommGroup K] [Fintype K] [Nonempty K]
    (C : Circuit σ (n₀ + n₁) m) (F : K → T → K × Bool) (tw : Slot C.topology → T) :
    CoalitionSimulator (yaoShareSchedule C K) (YaoIn n₀ n₁) (YaoCoins C K) (YaoShareOut m K) {1} :=
  fun xI yI => do
    let A ← ProbComp.uniform (Wire (n₀ + n₁) C.size → K × Bool)
    let R ← ProbComp.uniform (Row C.topology → K × Bool)
    let A' := overrideOutputLabels C (yI ⟨1, Finset.mem_singleton_self 1⟩) A
    let V := simulateWith C.topology F tw (fun _ => false) A' R
    return singletonView (evaluatorShareView C (xI ⟨1, Finset.mem_singleton_self 1⟩) V)

/-- Distinguisher on `(View C.topology K, Fin m → Bool → K)` induced by a distinguisher `D` on the
evaluator's joint view and both parties' share outputs. -/
@[expose] def yaoShareEvaluatorDistinguisher (C : Circuit σ (n₀ + n₁) m) (x₁ : Fin n₁ → Bool)
    (y : Fin m → Bool)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) i) ×
      ((i : Fin 2) → YaoShareOut m K i) → ProbComp Bool)
    (V : View C.topology K) (outKey : Fin m → Bool → K) : ProbComp Bool :=
  D (singletonView (evaluatorShareView C x₁ V), yaoShareOutputs outKey V.decoding y)

variable [AddCommGroup K]

/-- The garbler's message in share-output Yao from its input and coins. -/
@[expose] def yaoShareSend (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (st : (Fin n₀ → Bool) × GarblerCoins C K) : YaoShareMessage n₀ C.topology K :=
  let (x₀, c) := st
  .ofGarbled (garbleWith C I F tw c.key c.perm) x₀

/-- The oblivious-transfer queries in share-output Yao. -/
@[expose] def yaoShareQuery (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (s : Fin 2)
    (st : (YaoIn n₀ n₁ s × YaoCoins C K s) ×
      (Round.message (spec := batchOTSpec n₁ (K × Bool)) 0 1
        (YaoShareMessage n₀ C.topology K)).Received s) :
    (batchOTSpec n₁ (K × Bool)).Query () s :=
  Fin.cases
    (motive := fun s => (YaoIn n₀ n₁ s × YaoCoins C K s) ×
      (Round.message (spec := batchOTSpec n₁ (K × Bool)) 0 1
        (YaoShareMessage n₀ C.topology K)).Received s → (batchOTSpec n₁ (K × Bool)).Query () s)
    (fun ((_, c), _) j => (garbleWith C I F tw c.key c.perm).encoding (Fin.natAdd n₀ j))
    (fun _ ((x₁, _), _) => x₁) s st

/-- The outputs of share-output Yao: party `0` outputs `(outputKeys, outputDecoding)` from its
coins, and party `1` outputs the evaluated active output wire labels. -/
@[expose] def yaoShareOutput (C : Circuit σ (n₀ + n₁) m) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (i : Fin 2) (st : YaoShareFinal C K i) : YaoShareOut m K i :=
  Fin.cases (motive := fun i => YaoShareFinal C K i → YaoShareOut m K i)
    (fun (((_, c), _), _) => (outputKeys C c.key c.perm, outputDecoding C c.perm))
    (fun j ((_, msg), ot) => yaoShareEval F tw (msg (Fin.fin_one_eq_zero j ▸ rfl))
      (ot 1 (Fin.fin_one_eq_zero j ▸ rfl)))
    i st

/-- **Share-output Yao protocol** in the batched oblivious-transfer hybrid model: like
`yaoProtocol`, except the garbler omits output decoding bits from its message and keeps the output
wire keys and permutation bits as its local output share while the evaluator outputs the active
output labels. -/
@[expose] noncomputable def yaoShareProtocol [Fintype K] [Nonempty K]
    (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) :
    Protocol 2 (batchOTSpec n₁ (K × Bool)) (yaoShareSchedule C K) (YaoIn n₀ n₁) (YaoCoins C K)
      (YaoShareOut m K) where
  sampleCoins i := Fin.cases (motive := fun i => ProbComp (YaoCoins C K i))
    (sampleGarblerCoins C K) (fun _ => pure ()) i
  steps :=
    .message (yaoShareSend C I F tw)
      (.oracle (yaoShareQuery C I F tw) (.done (yaoShareOutput C F tw)))

private def yaoShareReceived (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (st : (i : Fin 2) → YaoIn n₀ n₁ i × YaoCoins C K i) (i : Fin 2) :
    (yaoShareSchedule C K).Received i :=
  (Round.deliverMessage (yaoShareSend C I F tw (st 0)) i,
    Round.deliverOracle (spec := batchOTSpec n₁ (K × Bool)) (op := ())
      (Function.Embedding.refl (Fin 2))
      (batchOTAnswer fun s =>
        yaoShareQuery C I F tw s
          (st s, Round.deliverMessage (yaoShareSend C I F tw (st 0)) s)) i, ())

private theorem evalWith_yaoShareSteps [Fintype K] [Nonempty K] (C : Circuit σ (n₀ + n₁) m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (st : (i : Fin 2) → YaoIn n₀ n₁ i × YaoCoins C K i) :
    (yaoShareProtocol C I F tw).steps.evalWith (batchOTWorld n₁ (K × Bool)) st =
      PMF.pure (yaoShareReceived C I F tw st) := by
  refine (Steps.evalWith_message _ _ _ _).trans
    ((congrArg (PMF.map _) (Steps.evalWith_oracle _ _ _ _)).trans ?_)
  simp only [pmf_norm, Steps.evalWith_done, batchOTWorld]
  rfl

private theorem eval_pi_yaoShareSampleCoins [Fintype K] [Nonempty K] (C : Circuit σ (n₀ + n₁) m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T) :
    ProbComp.eval (OracleComp.pi (yaoShareProtocol C I F tw).sampleCoins) =
      (ProbComp.eval (sampleGarblerCoins C K)).map (yaoCoins C) := by
  have hs1 : ProbComp.eval ((yaoShareProtocol C I F tw).sampleCoins (Fin.succ 0)) =
      PMF.pure (() : YaoCoins C K (Fin.succ 0)) := rfl
  simp only [OracleComp.pi_succ, OracleComp.pi_zero, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, hs1]
  erw [PMF.pure_bind]
  simp only [PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure (funext fun i => ?_))
  fin_cases i <;> rfl

private theorem yaoShareEval_ofGarbled (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (c : GarblerCoins C K)
    (x₀ : Fin n₀ → Bool) (x₁ : Fin n₁ → Bool) :
    yaoShareEval F tw (.ofGarbled (garbleWith C I F tw c.key c.perm) x₀)
        (fun j => (garbleWith C I F tw c.key c.perm).encoding (Fin.natAdd n₀ j) (x₁ j)) =
      fun o =>
        (outputKeys C c.key c.perm o (C.eval I (Fin.append x₀ x₁) o),
          C.eval I (Fin.append x₀ x₁) o + outputDecoding C c.perm o) := by
  have hEnc : Fin.append (YaoShareMessage.ofGarbled (garbleWith C I F tw c.key c.perm) x₀).labels
      (fun j => (garbleWith C I F tw c.key c.perm).encoding (Fin.natAdd n₀ j) (x₁ j)) =
      encode (inputEncoding c.key c.perm) (Fin.append x₀ x₁) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
      simp only [YaoShareMessage.ofGarbled, garbleWith, Fin.append_left, Fin.append_right, encode]
  have hEval := evaluate_eq_of_evalStep C.isOrdered_topology F tw
    (garbleTable C I F tw c.key c.perm) (encode (inputEncoding c.key c.perm) (Fin.append x₀ x₁))
    (activeLabel C I c.key c.perm (Fin.append x₀ x₁))
    (evalStep_activeLabel C I F tw c.key c.perm (Fin.append x₀ x₁))
  rw [yaoShareEval, hEnc]
  exact hEval

private theorem evalWith_yaoShare [Fintype K] [Nonempty K] (C : Circuit σ (n₀ + n₁) m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : (i : Fin 2) → YaoIn n₀ n₁ i) :
    (yaoShareProtocol C I F tw).evalWith (batchOTWorld n₁ (K × Bool)) x =
      (ProbComp.eval (sampleGarblerCoins C K)).map fun c =>
        (fun i => ⟨x i, yaoCoins C c i,
            yaoShareReceived C I F tw (fun i => (x i, yaoCoins C c i)) i⟩,
          yaoShareOutputs (outputKeys C c.key c.perm) (outputDecoding C c.perm)
            (C.eval I (yaoInput x))) := by
  rw [Protocol.evalWith_eq, eval_pi_yaoShareSampleCoins]
  simp only [evalWith_yaoShareSteps, PMF.pure_map, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun c =>
    congrArg PMF.pure (Prod.ext rfl (funext fun i => ?_)))
  fin_cases i
  · rfl
  · exact yaoShareEval_ofGarbled C I F tw c (x 0) (x 1)

private theorem yaoShareReceived_one (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : (i : Fin 2) → YaoIn n₀ n₁ i) (c : GarblerCoins C K) :
    (⟨x 1, yaoCoins C c 1, yaoShareReceived C I F tw (fun i => (x i, yaoCoins C c i)) 1⟩ :
        PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) 1) =
      evaluatorShareView C (x 1) ((garbleWith C I F tw c.key c.perm).view (yaoInput x)) := by
  refine PartyView.ext rfl rfl (Prod.ext
    (Round.received_message_ext fun _ => YaoShareMessage.ext rfl (funext fun i =>
      congrArg ((garbleWith C I F tw c.key c.perm).encoding _)
        (Fin.append_left (x 0 : Fin n₀ → Bool) (x 1 : Fin n₁ → Bool) i).symm))
    (Prod.ext (Round.received_oracle_ext fun s hs => ?_) rfl))
  fin_cases s
  · simp at hs
  · exact funext fun j => congrArg ((garbleWith C I F tw c.key c.perm).encoding _)
      (Fin.append_right (x 0 : Fin n₀ → Bool) (x 1 : Fin n₁ → Bool) j).symm

private theorem yaoShareReceived_zero (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : (i : Fin 2) → YaoIn n₀ n₁ i) (c : GarblerCoins C K) :
    (⟨x 0, yaoCoins C c 0, yaoShareReceived C I F tw (fun i => (x i, yaoCoins C c i)) 0⟩ :
        PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) 0) =
      garblerShareView C (x 0) c := by
  refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _)
    (Prod.ext (Round.received_oracle_ext fun s hs => ?_) rfl))
  fin_cases s
  · rfl
  · simp at hs

/-- **Correctness**: in every run of `yaoShareProtocol`, the evaluator outputs the active output
labels `(gKey o (y o), y o + gPerm o)` matching the garbler's output share `(gKey, gPerm)` and the
circuit value `y = C.eval I (yaoInput x)`. -/
theorem yaoShare_output_of_mem_support [Fintype K] [Nonempty K] (C : Circuit σ (n₀ + n₁) m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : (i : Fin 2) → YaoIn n₀ n₁ i)
    {r : ((i : Fin 2) → PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) i) ×
      ((i : Fin 2) → YaoShareOut m K i)}
    (hr : r ∈ ((yaoShareProtocol C I F tw).evalWith (batchOTWorld n₁ (K × Bool)) x).support) :
    r.2 1 = fun o =>
      ((r.2 0).1 o (C.eval I (yaoInput x) o), C.eval I (yaoInput x) o + (r.2 0).2 o) := by
  rw [evalWith_yaoShare, PMF.mem_support_map_iff] at hr
  obtain ⟨_, -, rfl⟩ := hr
  rfl

private noncomputable def wireSplitEquiv {α : Type} (C : Circuit σ (n₀ + n₁) m)
    (hOutInj : Function.Injective C.outputs) :
    (Wire (n₀ + n₁) C.size → α) ≃
      ((Fin m → α) × ({w : Wire (n₀ + n₁) C.size // w ∉ Set.range C.outputs} → α)) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ Set.range C.outputs) fun _ => α).trans
    (Equiv.prodCongr ((Equiv.ofInjective C.outputs hOutInj).arrowCongr (Equiv.refl α)).symm
      (Equiv.refl _))

private theorem wireSplitEquiv_symm_eq_extend {α : Type} (C : Circuit σ (n₀ + n₁) m)
    (hOutInj : Function.Injective C.outputs) (u : Fin m → α) (v : Wire (n₀ + n₁) C.size → α) :
    Function.extend C.outputs u v =
      (wireSplitEquiv C hOutInj).symm (u, (wireSplitEquiv C hOutInj v).2) := by
  apply (wireSplitEquiv C hOutInj).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (funext fun o => ?_) (funext fun w => ?_)
  · exact hOutInj.extend_apply u v o
  · exact Function.extend_apply' u v w.val w.property

private noncomputable def garblerCoinsSplitEquiv (C : Circuit σ (n₀ + n₁) m) (K : Type)
    (hOutInj : Function.Injective C.outputs) :
    ((Wire (n₀ + n₁) C.size × Bool → K) × (Wire (n₀ + n₁) C.size → Bool)) ≃
      ((Fin m → Bool → K) × (Fin m → Bool)) ×
        (({w : Wire (n₀ + n₁) C.size // w ∉ Set.range C.outputs} → Bool → K) ×
          ({w : Wire (n₀ + n₁) C.size // w ∉ Set.range C.outputs} → Bool)) :=
  let eSplit :=
    (Equiv.prodCongr ((Equiv.curry _ _ _).trans (wireSplitEquiv C hOutInj))
      (wireSplitEquiv C hOutInj)).trans (Equiv.prodProdProdComm _ _ _ _)
  let eTwist : ((Fin m → Bool → K) × (Fin m → Bool)) ≃ ((Fin m → Bool → K) × (Fin m → Bool)) :=
    { toFun p := (fun o b => p.1 o (b + p.2 o), p.2)
      invFun p := (fun o b => p.1 o (b + p.2 o), p.2)
      left_inv p := Prod.ext (funext fun o => funext fun b => by
        dsimp only
        rw [add_assoc, BooleanRing.add_self, add_zero]) rfl
      right_inv p := Prod.ext (funext fun o => funext fun b => by
        dsimp only
        rw [add_assoc, BooleanRing.add_self, add_zero]) rfl }
  eSplit.trans (Equiv.prodCongr eTwist (Equiv.refl _))

omit [AddCommGroup K] in
private theorem eval_overrideOutputCoins [Fintype K] [Nonempty K] (C : Circuit σ (n₀ + n₁) m)
    (hOutInj : Function.Injective C.outputs) :
    ((PMF.uniformOfFintype (Fin m → Bool → K)).bind fun gKey =>
      (PMF.uniformOfFintype (Fin m → Bool)).bind fun gPerm =>
        (ProbComp.eval (sampleGarblerCoins C K)).map fun c =>
          (overrideOutputCoins C gKey gPerm c, (gKey, gPerm))) =
      (ProbComp.eval (sampleGarblerCoins C K)).map fun c =>
        (c, (outputKeys C c.key c.perm, outputDecoding C c.perm)) := by
  classical
  let e := garblerCoinsSplitEquiv C K hOutInj
  have hov : ∀ gKey gPerm key perm,
      overrideOutputCoins C gKey gPerm ⟨key, perm⟩ =
        ⟨(e.symm ((gKey, gPerm), (e (key, perm)).2)).1,
          (e.symm ((gKey, gPerm), (e (key, perm)).2)).2⟩ := fun gKey gPerm key perm => by
    have hkey : (fun wc : Wire (n₀ + n₁) C.size × Bool =>
        Function.extend C.outputs (fun o b => gKey o (b + gPerm o))
          (fun w b => key (w, b)) wc.1 wc.2) =
        (e.symm ((gKey, gPerm), (e (key, perm)).2)).1 := funext fun ⟨w, col⟩ =>
      congrFun (congrFun (wireSplitEquiv_symm_eq_extend C hOutInj
        (fun o b => gKey o (b + gPerm o)) (fun w b => key (w, b))) w) col
    exact congrArg₂ GarblerCoins.mk hkey (wireSplitEquiv_symm_eq_extend C hOutInj gPerm perm)
  have hinner : ∀ (gKey : Fin m → Bool → K) (gPerm : Fin m → Bool),
      ((PMF.uniformOfFintype (Wire (n₀ + n₁) C.size × Bool → K)).bind fun key =>
        (PMF.uniformOfFintype (Wire (n₀ + n₁) C.size → Bool)).bind fun perm =>
          PMF.pure (GarblerCoins.mk (e.symm ((gKey, gPerm), (e (key, perm)).2)).1
            (e.symm ((gKey, gPerm), (e (key, perm)).2)).2, (gKey, gPerm))) =
      (PMF.uniformOfFintype
        (({w : Wire (n₀ + n₁) C.size // w ∉ Set.range C.outputs} → Bool → K) ×
          ({w : Wire (n₀ + n₁) C.size // w ∉ Set.range C.outputs} → Bool))).bind fun rest =>
        PMF.pure (GarblerCoins.mk (e.symm ((gKey, gPerm), rest)).1
          (e.symm ((gKey, gPerm), rest)).2, (gKey, gPerm)) := fun gKey gPerm => by
    rw [← PMF.bind_const (PMF.uniformOfFintype ((Fin m → Bool → K) × (Fin m → Bool)))
      ((PMF.uniformOfFintype _).bind fun rest =>
        PMF.pure (GarblerCoins.mk (e.symm ((gKey, gPerm), rest)).1
          (e.symm ((gKey, gPerm), rest)).2, (gKey, gPerm)))]
    relabel_uniform e with p
  simp only [sampleGarblerCoins, pmf_norm, ProbComp.eval_uniform, hov, hinner]
  relabel_uniform e.symm with qr
  have hfst : (outputKeys C (e.symm qr).1 (e.symm qr).2, outputDecoding C (e.symm qr).2) =
      (e (e.symm qr)).1 := rfl
  simp only [hfst, Equiv.apply_symm_apply]

/-- **Perfect privacy against the garbler**: when `C.outputs` is injective, the ideal joint
distribution with `yaoShareGarblerSim` equals the real joint distribution of `yaoShareProtocol`. -/
theorem idealJoint_yaoShare_garbler [Fintype K] [Nonempty K] (C : Circuit σ (n₀ + n₁) m)
    (hOutInj : Function.Injective C.outputs) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (x : (i : Fin 2) → YaoIn n₀ n₁ i) :
    ProbComp.eval (idealJoint (yaoShareFunctionality C I) {0} (yaoShareGarblerSim C K) x) =
      (yaoShareProtocol C I F tw).realJoint (batchOTWorld n₁ (K × Bool)) {0} x := by
  let f : GarblerCoins C K × ((Fin m → Bool → K) × (Fin m → Bool)) →
      ((i : ({0} : Finset (Fin 2))) →
        PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) i) ×
      ((i : Fin 2) → YaoShareOut m K i) := fun p =>
    (singletonView (garblerShareView C (x 0) p.1),
      yaoShareOutputs p.2.1 p.2.2 (C.eval I (yaoInput x)))
  have hreal : (yaoShareProtocol C I F tw).realJoint (batchOTWorld n₁ (K × Bool)) {0} x =
      ((ProbComp.eval (sampleGarblerCoins C K)).map fun c =>
        (c, (outputKeys C c.key c.perm, outputDecoding C c.perm))).map f := by
    rw [Protocol.realJoint, evalWith_yaoShare, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun c => ?_)
    simp only [Function.comp_apply, Prod.map, id, restrict_singleton, yaoShareReceived_zero, f]
  rw [hreal, ← eval_overrideOutputCoins C hOutInj]
  simp only [idealJoint, yaoShareFunctionality, yaoShareGarblerSim, pmf_norm, ProbComp.eval_uniform,
    f, yaoShareOutputs, Finset.restrict, ← PMF.bind_pure_comp, Function.comp_def]
  rfl

/-- A corrupted garbler has advantage zero against every distinguisher when `C.outputs` is
injective. -/
theorem semiHonestAdvantage_yaoShare_garbler [Fintype K] [Nonempty K] (C : Circuit σ (n₀ + n₁) m)
    (hOutInj : Function.Injective C.outputs) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (x : (i : Fin 2) → YaoIn n₀ n₁ i)
    (D : ((i : ({0} : Finset (Fin 2))) →
        PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) i) ×
      ((i : Fin 2) → YaoShareOut m K i) → ProbComp Bool) :
    semiHonestAdvantage (yaoShareProtocol C I F tw) (batchOTWorld n₁ (K × Bool))
      (yaoShareFunctionality C I) {0} (yaoShareGarblerSim C K) x D = 0 :=
  (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ x).mpr
    (idealJoint_yaoShare_garbler C hOutInj I F tw x) D

private def outputShareEquiv (y : Fin m → Bool) :
    ((Fin m → K × Bool) × (Fin m → K)) ≃ ((Fin m → Bool → K) × (Fin m → Bool)) where
  toFun p :=
    (fun o b => if b = y o then (p.1 o).1 else p.2 o, fun o => (p.1 o).2 + y o)
  invFun q :=
    (fun o => (q.1 o (y o), y o + q.2 o), fun o => q.1 o (!(y o)))
  left_inv p := by
    refine Prod.ext (funext fun o => Prod.ext ?_ ?_) (funext fun o => ?_)
    · simp only [ite_true]
    · dsimp only
      rw [add_comm ((p.1 o).2), ← add_assoc, BooleanRing.add_self, zero_add]
    · simp only [Bool.not_eq_self, ite_false]
  right_inv q := by
    refine Prod.ext (funext fun o => funext fun b => ?_) (funext fun o => ?_)
    · by_cases h : b = y o
      · simp only [h, ite_true]
      · simp only [Bool.eq_not_of_ne h, Bool.not_eq_self, ite_false]
    · dsimp only
      rw [add_comm (y o), add_assoc, BooleanRing.add_self, add_zero]

omit [AddCommGroup K] in
private theorem eval_overrideOutputLabels [Fintype K] [Nonempty K] (C : Circuit σ (n₀ + n₁) m)
    (hOutInj : Function.Injective C.outputs) (y : Fin m → Bool) :
    ((PMF.uniformOfFintype (Fin m → Bool → K)).bind fun gKey =>
      (PMF.uniformOfFintype (Fin m → Bool)).bind fun gPerm =>
        (PMF.uniformOfFintype (Wire (n₀ + n₁) C.size → K × Bool)).map fun A =>
          (overrideOutputLabels C (fun o => (gKey o (y o), y o + gPerm o)) A, (gKey, gPerm))) =
      (PMF.uniformOfFintype (Wire (n₀ + n₁) C.size → K × Bool)).bind fun A =>
        (PMF.uniformOfFintype (Fin m → K)).map fun B =>
          (A, (simOutputKeys C.topology y A B, fun o => (A (C.outputs o)).2 + y o)) := by
  classical
  let eOut := outputShareEquiv (K := K) y
  let eW := wireSplitEquiv (α := K × Bool) C hOutInj
  let eAll :=
    (Equiv.prodCongr eOut.symm (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
          ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr eW.symm (Equiv.refl _)))))
  have hA (act : Fin m → K × Bool) (out : (Fin m → Bool → K) × (Fin m → Bool)) :
      ((PMF.uniformOfFintype (Wire (n₀ + n₁) C.size → K × Bool)).map fun A =>
        ((wireSplitEquiv C hOutInj).symm (act, (wireSplitEquiv C hOutInj A).2), out)) =
      (PMF.uniformOfFintype
        ({w : Wire (n₀ + n₁) C.size // w ∉ Set.range C.outputs} → K × Bool)).map fun rest =>
        (eW.symm (act, rest), out) := by
    conv_rhs => rw [← PMF.uniformOfFintype_prod_map_snd (α := Fin m → K × Bool), PMF.map_comp]
    relabel_uniform eW with A
  simp only [overrideOutputLabels, wireSplitEquiv_symm_eq_extend C hOutInj, hA]
  relabel_uniform eAll with p
  have heAll : eAll p = (eW.symm ((eOut.symm p.1).1, p.2), (eOut.symm p.1).2) := rfl
  have hOut o : eW.symm ((eOut.symm p.1).1, p.2) (C.outputs o) = (eOut.symm p.1).1 o :=
    congrFun (congrArg Prod.fst (eW.apply_symm_apply ((eOut.symm p.1).1, p.2))) o
  rw [heAll]
  refine Prod.ext rfl (Prod.ext (funext fun o => funext fun b => ?_) (funext fun o => ?_))
  · simp only [simOutputKeys, Circuit.topology, hOut]
    by_cases h : b = y o
    · exact h.symm ▸ (ite_eq_left rfl).symm
    · exact (Bool.eq_not_of_ne h).symm ▸ (ite_eq_right (Bool.not_eq_self (y o)).mp).symm
  · simp only [hOut]
    change p.1.2 o = (y o + p.1.2 o) + y o
    rw [add_comm (y o), add_assoc, BooleanRing.add_self, add_zero]

private theorem semiHonestAdvantage_yaoShare_evaluator_eq_garbling [Fintype K] [Nonempty K]
    (C : Circuit σ (n₀ + n₁) m) (hOutInj : Function.Injective C.outputs)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : (i : Fin 2) → YaoIn n₀ n₁ i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) i) ×
      ((i : Fin 2) → YaoShareOut m K i) → ProbComp Bool) :
    semiHonestAdvantage (yaoShareProtocol C I F tw) (batchOTWorld n₁ (K × Bool))
        (yaoShareFunctionality C I) {1} (yaoShareEvaluatorSim C F tw) x D =
      Game.advantage
        (realShareGame C I F tw (yaoInput x)
          (yaoShareEvaluatorDistinguisher C (x 1) (C.eval I (yaoInput x)) D))
        (simShareGame C I F tw (yaoInput x)
          (yaoShareEvaluatorDistinguisher C (x 1) (C.eval I (yaoInput x)) D)) := by
  rw [semiHonestAdvantage, Game.advantage_comm]
  congr 1
  · rw [Protocol.realJoint, evalWith_yaoShare, PMF.map_comp, PMF.bind_map, realShareGame]
    simp only [sampleGarblerCoins, yaoShareEvaluatorDistinguisher, pmf_norm, Prod.map, id,
      restrict_singleton, yaoShareReceived_one]
    rfl
  · let y := C.eval I (yaoInput x)
    let G (p : (Wire (n₀ + n₁) C.size → K × Bool) × ((Fin m → Bool → K) × (Fin m → Bool))) :
        PMF Bool :=
      (PMF.uniformOfFintype (Row C.topology → K × Bool)).bind fun R =>
        ProbComp.eval (D (singletonView (evaluatorShareView C (x 1)
          (simulateWith C.topology F tw (fun _ => false) p.1 R)), yaoShareOutputs p.2.1 p.2.2 y))
    have hIdeal : ProbComp.eval (idealJoint (yaoShareFunctionality C I) {1}
        (yaoShareEvaluatorSim C F tw) x >>= D) =
        (((PMF.uniformOfFintype (Fin m → Bool → K)).bind fun gKey =>
          (PMF.uniformOfFintype (Fin m → Bool)).bind fun gPerm =>
            (PMF.uniformOfFintype (Wire (n₀ + n₁) C.size → K × Bool)).map fun A =>
              (overrideOutputLabels C (fun o => (gKey o (y o), y o + gPerm o)) A,
                (gKey, gPerm))).bind G) := by
      simp only [idealJoint, yaoShareFunctionality, yaoShareEvaluatorSim, pmf_norm,
        ProbComp.eval_uniform, G, y, Finset.restrict, yaoShareOutputs]
      rfl
    rw [hIdeal, eval_overrideOutputLabels C hOutInj y]
    simp only [simShareGame, yaoShareEvaluatorDistinguisher, pmf_norm, ProbComp.eval_uniform, G, y]
    refine congrArg (PMF.bind _) (funext fun A => ?_)
    pmf_swap with B R
    rfl

section EvaluatorPrivacy

variable [Fintype K] [Nonempty K] [Fintype T] [DecidableEq T]

/-- **Privacy against the evaluator**: when `tw` is injective and `C`'s output wires are pairwise
distinct (`hOutInj`) and terminal (`hOutTerm`), the joint semi-honest advantage of any
distinguisher `D` against `yaoShareProtocol` with simulator `yaoShareEvaluatorSim` is at most the
sum of the `n₀ + n₁ + C.size` PRF advantages of `Garbling.reductionWithOut`. -/
theorem semiHonestAdvantage_yaoShare_evaluator_le (C : Circuit σ (n₀ + n₁) m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (htw : Function.Injective tw) (hOutInj : Function.Injective C.outputs)
    (hOutTerm : ∀ g s o, C.topology.wires g s ≠ C.outputs o) (x : (i : Fin 2) → YaoIn n₀ n₁ i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) i) ×
      ((i : Fin 2) → YaoShareOut m K i) → ProbComp Bool) :
    semiHonestAdvantage (yaoShareProtocol C I F tw) (batchOTWorld n₁ (K × Bool))
        (yaoShareFunctionality C I) {1} (yaoShareEvaluatorSim C F tw) x D ≤
      ∑ j ∈ Finset.range (n₀ + n₁ + C.size),
        PRF.advantage F (reductionWithOut C I F tw (yaoInput x)
          (yaoShareEvaluatorDistinguisher C (x 1) (C.eval I (yaoInput x)) D) j) :=
  (semiHonestAdvantage_yaoShare_evaluator_eq_garbling C hOutInj I F tw x D).trans_le
    (advantage_realShareGame_simShareGame_le C I F tw htw hOutInj hOutTerm _ _)

end EvaluatorPrivacy

/-! ### Non-Vacuity Witness -/

private example :
    let C : Circuit (fullSignature 2 Bool) (1 + 1) 1 :=
      { size := 1
        program := Program.empty.gate ⟨.fn fun v => xor (v 0) (v 1), ![Wire.input 0, Wire.input 1]⟩
        outputs _ := Wire.gate 0 }
    let F : Bool → Slot C.topology → Bool × Bool := fun k _ => (k, false)
    let x : (i : Fin 2) → YaoIn 1 1 i := Fin.cases (fun _ => true) (fun _ _ => false)
    let D0 : ((i : ({0} : Finset (Fin 2))) →
        PartyView (YaoIn 1 1) (YaoCoins C Bool) (yaoShareSchedule C Bool) i) ×
      ((i : Fin 2) → YaoShareOut 1 Bool i) → ProbComp Bool := fun _ => pure false
    let D1 : ((i : ({1} : Finset (Fin 2))) →
        PartyView (YaoIn 1 1) (YaoCoins C Bool) (yaoShareSchedule C Bool) i) ×
      ((i : Fin 2) → YaoShareOut 1 Bool i) → ProbComp Bool := fun _ => pure false
    (∀ r ∈ ((yaoShareProtocol C (fullInterpretation (k := 2)) F id).evalWith
        (batchOTWorld 1 (Bool × Bool)) x).support,
      r.2 1 = fun o => ((r.2 0).1 o true, true + (r.2 0).2 o)) ∧
    semiHonestAdvantage (yaoShareProtocol C (fullInterpretation (k := 2)) F id)
        (batchOTWorld 1 (Bool × Bool))
        (yaoShareFunctionality C (fullInterpretation (k := 2))) {0}
        (yaoShareGarblerSim C Bool) x D0 = 0 ∧
    semiHonestAdvantage (yaoShareProtocol C (fullInterpretation (k := 2)) F id)
        (batchOTWorld 1 (Bool × Bool))
        (yaoShareFunctionality C (fullInterpretation (k := 2))) {1}
        (yaoShareEvaluatorSim C F id) x D1 ≤
      ∑ j ∈ Finset.range (1 + 1 + C.size),
        PRF.advantage F (reductionWithOut C (fullInterpretation (k := 2)) F id (yaoInput x)
          (yaoShareEvaluatorDistinguisher C (x 1)
            (C.eval (fullInterpretation (k := 2)) (yaoInput x)) D1) j) := by
  intro C F x D0 D1
  have hOutInj : Function.Injective C.outputs := fun a b _ => Subsingleton.elim a b
  have hOutTerm : ∀ g s o, C.topology.wires g s ≠ C.outputs o := fun g s o => by
    fin_cases g
    fin_cases o
    dsimp only [C, Circuit.topology] at s ⊢
    revert s
    rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = Fin.last 0 from rfl, Program.lines_gate_last]
    intro s
    fin_cases s <;> decide
  have heval : C.eval (fullInterpretation (k := 2)) (yaoInput x) = fun _ => true := by
    funext o
    fin_cases o
    decide
  refine ⟨fun r hr => ?_,
    semiHonestAdvantage_yaoShare_garbler C hOutInj (fullInterpretation (k := 2)) F id x D0,
    semiHonestAdvantage_yaoShare_evaluator_le C (fullInterpretation (k := 2)) F id
      Function.injective_id hOutInj hOutTerm x D1⟩
  simpa only [heval] using
    yaoShare_output_of_mem_support C (fullInterpretation (k := 2)) F id x hr

end Cslib.Crypto.Protocols.MPC
