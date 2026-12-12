/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.PPT.Capture
public import CslibFrontier.Computability.Probabilistic.QueryBounds
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.HybridFunctionality
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Oracle.Run

/-!
# UC computational primitive and translator tests
-/

/-!
## A one-sample PRG distinguisher for a linked UC tester

The primitive challenger supplies one word. The distinguisher samples independent auxiliary
input and runs the linked UC context, answering its private sample port with that word.
`wordTest_isPPT` certifies the implementation on the unary parameter and the full challenge.
-/

public section

namespace CslibFrontierTests.Crypto.UCComputational.Primitive

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

abbrev SamplePort : Unit → Type := fun _ => List Bool

/-- An independent word is sampled at initialization and retained across calls. -/
abbrev resource (draw : ProbComp (List Bool)) : Machine OracleSpec.empty SamplePort where
  State := List Bool
  init := draw
  handle _ w := pure (w, w)

@[expose] def answer {α : Type} (K : ProbOracleComp SamplePort α) (r : List Bool) : ProbComp α :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin (fun _ => pure r)) K

@[expose] def wordTest (K : ℕ → List Bool → ProbOracleComp SamplePort Bool)
    (sampler : ℕ → ProbComp (List Bool)) (κ : ℕ) (r : List Bool) : ProbComp Bool := do
  let z ← sampler κ
  answer (K κ z) r

@[expose] noncomputable def sampleTest (K : ℕ → List Bool → ProbOracleComp SamplePort Bool)
    (sampler : ℕ → ProbComp (List Bool)) (κ : ℕ) : PRG.Adversary (Fin (2 * κ) → Bool) :=
  fun r => (wordTest K sampler κ (List.ofFn r)).eval

private theorem resource_runFrom {α : Type} (draw : ProbComp (List Bool))
    (K : ProbOracleComp SamplePort α) (r : List Bool) :
    (resource draw).runFrom K r =
      (fun a => (a, r)) <$> ProbOracleComp.sample (answer K r) := by
  induction K using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rw [Machine.runFrom_bind, Machine.runFrom_call]
    simp only [answer, OracleComp.interpret_bind, OracleComp.interpret_query,
      ProbOracleComp.sample_bind, map_bind]
    cases q with
    | inl k =>
      simp only [Machine.handler, OracleComp.sumHandler, StateT.run_lift, bind_assoc, pure_bind]
      exact congrArg (fun f => ProbOracleComp.sample (ProbComp.unifFin k) >>= f) (funext ih)
    | inr u =>
      simp only [Machine.handler, OracleComp.sumHandler, resource, StateT.run,
        ProbOracleComp.sample_pure, pure_bind]
      exact ih r

theorem resource_run {α : Type} (draw : ProbComp (List Bool)) (K : ProbOracleComp SamplePort α) :
    (resource draw).run K = (draw >>= fun r => answer K r) := by
  simp only [Machine.run, Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample]
  apply congrArg (fun f => draw >>= f)
  funext r
  rw [resource_runFrom, Functor.map_map]
  simp

abbrev GeneratorFamily := PRG.Family (fun κ => Fin κ → Bool) (fun κ => Fin (2 * κ) → Bool)

@[expose] noncomputable def generated (G : GeneratorFamily) (κ : ℕ) : ProbComp (List Bool) :=
  (fun s => List.ofFn (G κ (BitString.ofList κ s))) <$> BitString.sampleList κ

@[expose] noncomputable def uniformOutput (κ : ℕ) : ProbComp (List Bool) :=
  BitString.sampleList (2 * κ)

theorem generated_eval (G : GeneratorFamily) (κ : ℕ) :
    (generated G κ).eval = (G κ).outputDist.map List.ofFn := by
  simp [generated, PRG.Generator.outputDist, BitString.uniformList, PMF.map_comp, Function.comp_def]

@[expose] def sampleUnitDecoder : Decoder encUnit where
  decode _ := ()
  decode_enc _ := rfl
  computable := (ComputableInPolyTime.const (encIn := encBits) (encOut := encUnit) ()).exists_degree

/-- The resource has one operation and returns raw bits without framing. -/
@[expose] def sampleWire : WordInterface SamplePort :=
  WordInterface.net
    (⟨encUnit, sampleUnitDecoder, encBits, Decoder.bits⟩ : WordPort Unit (List Bool))

/-- An open caller compiled uniformly in the security parameter, imported reply cap and aux. -/
@[expose] def PackedPPT (K : ℕ → List Bool → ProbOracleComp SamplePort Bool) : Prop :=
  IsOraclePPTOn encEnvParam encBool (fun e : EnvParam =>
    ProbOracleComp.lowerWith sampleWire e.replyBound (K e.secParam e.aux))

private theorem run_lower_fixed (K : ProbOracleComp SamplePort Bool) (r : List Bool) :
    ((K.lowerWith sampleWire r.length).run (fun _ => pure r)) = answer K r := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.run_simulate]
  change K.run _ = K.run (fun _ => pure r)
  apply congrArg K.run
  funext q
  unfold WordInterface.lowerQuery
  rw [ProbOracleComp.run_map, ProbOracleComp.run_map, ProbOracleComp.run_query]
  simp [sampleWire, WordInterface.net, Decoder.bits]

/-- Close the last port with the challenge supplied as actual input. The executable reads
its length, prepares the original caller parameters and pays for supplying the full word. -/
theorem wordTest_isPPT {K : ℕ → List Bool → ProbOracleComp SamplePort Bool}
    (hK : PackedPPT K) {sampler : ℕ → ProbComp (List Bool)}
    (hs : IsPPTOn encUnary encBits sampler) :
    IsPPTOn (encProd encUnary encBits) encBool
      (fun input : ℕ × List Bool => wordTest K sampler input.1 input.2) := by
  let inputEnc := encProd encUnary encBits
  let tripleEnc := encProd inputEnc encBits
  let prepare := fun a : (ℕ × List Bool) × List Bool =>
    (⟨a.1.1, a.1.2.length, a.2⟩ : EnvParam)
  have hword : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.2)
      tripleEnc encBits := by unfold tripleEnc inputEnc; fun_prop
  have hlen : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.2.length)
      tripleEnc encUnary := by
    simpa only [encBits_apply, Function.comp_def] using
      (ComputableInPolyTime.encoding_length encBits).comp hword
  have hp : ComputableInPolyTime prepare tripleEnc encEnvParam := by
    have hk : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.1)
        tripleEnc encUnary := by unfold tripleEnc inputEnc; fun_prop
    have hz := ComputableInPolyTime.snd inputEnc encBits
    unfold prepare
    fun_prop
  let O := fun (a : (ℕ × List Bool) × List Bool) (_ : sampleWire.Channel × List Bool) =>
    StateT.lift (σ := Unit) (pure a.1.2 : ProbComp (List Bool))
  let HEnc := encHandlerCall tripleEnc (encFinite sampleWire.Channel) encUnit
  have ho : IsPPTOn HEnc (encProd encBits encUnit)
      (fun p : ((ℕ × List Bool) × List Bool) × (sampleWire.Channel × List Bool) × Unit =>
        O p.1 p.2.1 p.2.2) := by
    have proj : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (sampleWire.Channel × List Bool) × Unit => p.1)
        HEnc tripleEnc := by unfold HEnc encHandlerCall; fun_prop
    exact ((hword.comp proj).prod
      (ComputableInPolyTime.const (encIn := HEnc) (encOut := encUnit) ())).isPPTOn
  have hresources := hlen.comp (ComputableInPolyTime.fst tripleEnc encBits)
  have hrun := (show IsOraclePPTOn encEnvParam encBool _ from hK).isPPTOn_runState
    (oracle := O) (initial := fun _ => ()) (resources := fun a _ => a.1.2.length)
    hp ho (ComputableInPolyTime.const (encIn := tripleEnc) (encOut := encUnit) ())
    (fun _ _ => True) (fun _ => trivial) hresources (by
      intro a q s _ x hx
      change x ∈ (pure (a.1.2, s) : PMF (List Bool × Unit)).support at hx
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
      exact ⟨trivial, le_rfl, Nat.le_add_right _ _⟩)
  have hclosed : IsPPTOn tripleEnc encBool (fun a : (ℕ × List Bool) × List Bool =>
      answer (K a.1.1 a.2) a.1.2) := by
    refine (hrun.map (ComputableInPolyTime.fst encBool encUnit)).congr fun a => ?_
    dsimp only [O, prepare]
    rw [ProbOracleComp.runState_lift, run_lower_fixed]
    simp
  exact (hs.preprocess (ComputableInPolyTime.fst encUnary encBits)).bind_with hclosed

/-- The same word program realizes the finite test family in Frontier's uniform PRG game. -/
theorem sampleTest_admissible {K : ℕ → List Bool → ProbOracleComp SamplePort Bool}
    (hK : PackedPPT K) {sampler : ℕ → ProbComp (List Bool)}
    (hs : IsPPTOn encUnary encBits sampler) :
    IsPPTBitStringTest (sampleTest K sampler) :=
  ⟨wordTest K sampler, wordTest_isPPT hK hs, fun _ _ => rfl⟩

/-- The generated and uniform laws for any single private-word context. -/
theorem challenge_advantage (G : GeneratorFamily)
    (K : ℕ → List Bool → ProbOracleComp SamplePort Bool) (aux : Computational.Sampler) (κ : ℕ) :
    let test := fun r => (Primitive.wordTest K aux κ r).eval
    Game.advantage ((Primitive.generated G κ).eval.bind test)
      ((Primitive.uniformOutput κ).eval.bind test) =
    Game.advantage ((G κ).realExperiment (Primitive.sampleTest K aux κ))
      (PRG.Generator.idealExperiment (Primitive.sampleTest K aux κ)) := by
  dsimp only
  rw [Primitive.generated_eval, Primitive.uniformOutput,
    BitString.eval_sampleList, BitString.uniformList, PRG.Generator.realExperiment,
    PRG.Generator.idealExperiment, PMF.bind_map, PMF.bind_map]
  rfl

/-- The ordinary service reply consists of an option tag and a framed pair of words. -/
@[expose] def serviceParty : WordPort (Fin 1 × List Bool) (Option (List Bool × List Bool)) :=
  WordPort.party
    ⟨encBits, Decoder.bits, encProd encBits encBits, Decoder.pair Decoder.bits Decoder.bits⟩

variable {Q R : Type}

/-- Pack a one-party service with a private word port, retaining its own routed
handlers and state. Both caps quantify over the remaining external function oracle. -/
theorem packed_service {I O N B : Type} (H : HybridFunctionality 1 I O N B SamplePort)
    (party : WordPort (Fin 1 × I) (Option O)) (raw : WordPort N B) {ctl : WordPort Q R}
    {C : Finset (Fin 1)} {A : ExecAdversary 1 I O N B Q R} {Z : Environment 1 I O Q R}
    (hH : Machine.IsPPTFamily H.toMachine sampleWire (WordInterface.protocol party raw))
    (hA : A.IsPPT (WordPort.sum party raw) ctl) (hZ : Z.IsPPT party ctl)
    (capA : Computational.AdversaryCap party (WordPort.sum party raw) ctl A C Z)
    (capH : Computational.ReplyCap (fun k set => routeCorrupt set (H.toMachine k set))
      sampleWire party (WordPort.sum party raw) C (absorbAdversary C A Z)) :
    PackedPPT (fun k z => (routeCorrupt C (H.toMachine k C)).link (absorbAdversary C A Z k z)) := by
  obtain ⟨capA, polyA, reachA⟩ := capA
  obtain ⟨capF, polyF, reachF⟩ := capH
  have packedAZ : (absorbAdversary C A Z).IsPPT party (WordPort.sum party raw) :=
    hZ.link_of_reachable (hA.liftAdversary (party := party)) C capA polyA reachA
  have index : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin 1)) :=
    (ComputableInPolyTime.const (encIn := encBits) (encOut := encFinite (Fin 1))
      (0 : Fin 1)).of_enc_eq (fun _ => congrArg _ (Subsingleton.elim _ _))
  exact packedAZ.isOraclePPTOn_lowerWith_link_of_reachable (hH.routeCorrupt index)
    C capF polyF reachF

end CslibFrontierTests.Crypto.UCComputational.Primitive

end

/-!
## A command translator for a one-use child

The real child saves the raw setting bit. The ideal child saves its complement. Both release
the complete private word on the first authorized party input. The child translator
complements raw commands and preserves routed party inputs. Its lifted simulator also checks
the reply tags on the parent interface.
-/

public section

namespace CslibFrontierTests.Crypto.UCComputational.Relay

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

abbrev Word := List Bool

/-- Forward one translated request and project its typed response. -/
@[expose] def forward {Q R : Type} (req : Q → Q) (ans : Q → R → R) :
    Adversary 1 Q R Q R := fun _ _ => {
  State := PUnit
  init := pure PUnit.unit
  handle q s := (fun r => (ans q r,s)) <$> ProbOracleComp.query (spec := netSpec Q R) (req q) }

/-- Polynomial-time request translation and response projection certify this open relay. -/
theorem forward_ppt {Q R : Type} (port : WordPort Q R) (req : Q → Q) (ans : Q → R → R)
    (hreq : ComputableInPolyTime req port.query port.query)
    (hans : ComputableInPolyTime (fun x : Q × R => ans x.1 x.2)
      (encProd port.query port.reply) port.reply) :
    (forward req ans).IsPPT port port := by
  let T := PPTParam 1 × (Unit × Word) × Word
  let enc := encHandlerCall (encPPTParam 1) (encFinite Unit) encBits
  let read := fun x : T => port.queryDecoder.decode x.2.1.2
  have hr : ComputableInPolyTime read enc port.query := port.queryDecoder.computableInPolyTime.comp
    (by unfold enc T encHandlerCall; fun_prop)
  have bound : ComputableInPolyTime (fun x : T => x.1.replyBound) enc encUnary := by
    unfold enc T encHandlerCall; fun_prop
  have send := (IsOraclePPTOn.query_take () (hreq.comp hr).encoding_comp bound).map
    port.replyDecoder.computableInPolyTime
  have hcalc := (hans.comp ((hr.comp (ComputableInPolyTime.fst enc port.reply)).prod
    (ComputableInPolyTime.snd enc port.reply))).encoding_comp
  have impl := send.map_with (f := fun x r => (port.reply (ans (read x) r), ([] : Word)))
    (hcalc.prod (ComputableInPolyTime.const (encIn := encProd enc port.reply)
      (encOut := encBits) []))
  refine ⟨{ codec := fun _ _ => punitWordCodec
            init := (ComputableInPolyTime.const (encIn := encPPTParam 1)
               (encOut := encBits) []).isPPTOn
            handle := ?_
            normalize := ComputableInPolyTime.const (encIn := encProd (encPPTParam 1) encBits) []
            growth _ _ := 0
            growth_poly := PolyBounded.const 0
            preserve := ?_ }⟩
  · refine impl.congr fun x σ o t => ?_
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp [wordHandle, forward, punitWordCodec, StateT.run, read, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net, Functor.map_map]
    rfl
  · intro p rq s v hv
    obtain ⟨y,_,rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hv
    rfl

variable {I O N B J K X Y Q R : Type}

private abbrev CQ := RoutedNetQ 1 J X
private abbrev CR := RoutedNetR K Y
private abbrev OQ := RoutedNetQ 1 I (N ⊕ CQ (J := J) (X := X))
private abbrev ORsp := RoutedNetR O (B ⊕ CR (K := K) (Y := Y))

private def childQuery : OQ (I := I) (N := N) (J := J) (X := X) → Bool
  | .inr (.inr _) => true
  | _ => false

private def project (q : OQ (I := I) (N := N) (J := J) (X := X))
    (r : ORsp (O := O) (B := B) (K := K) (Y := Y)) : ORsp (O := O) (B := B) (K := K) (Y := Y) :=
  if childQuery q then .inr (.inr (subReply r)) else outerReply r

variable (party : WordPort (Fin 1 × I) (Option O)) (raw : WordPort N B)
    (sub : WordPort (Fin 1 × J) (Option K)) (subNet : WordPort X Y)
local notation "net" => Computational.outerNetPort party raw sub subNet
local notation "child" => WordPort.sum sub subNet
local notation "inner" => WordPort.sum raw child

private theorem project_ppt :
    ComputableInPolyTime (fun x => project x.1 x.2)
      (encProd (net).query (net).reply) (net).reply := by
  have tag : ComputableInPolyTime childQuery (net).query encBool := by
    let left := ComputableInPolyTime.const (encIn := party.query) (encOut := encBool) false
    let mid := ComputableInPolyTime.const (encIn := raw.query) (encOut := encBool) false
    let right := ComputableInPolyTime.const (encIn := (child).query) (encOut := encBool) true
    exact (ComputableInPolyTime.sumElim left (ComputableInPolyTime.sumElim mid right)).of_enc_eq
      (fun q => by rcases q with _ | (_ | _) <;> rfl)
  let left := ComputableInPolyTime.sumInl party.reply (inner).reply
  let right := ComputableInPolyTime.sumInr party.reply (inner).reply
  let rawTag := right.comp (ComputableInPolyTime.sumInl raw.reply (child).reply)
  let childTag := right.comp (ComputableInPolyTime.sumInr raw.reply (child).reply)
  have outer : ComputableInPolyTime outerReply (net).reply (net).reply := by
    let miss := ComputableInPolyTime.const (encIn := (child).reply)
      (encOut := (net).reply) (.inl none)
    exact (ComputableInPolyTime.sumElim left (ComputableInPolyTime.sumElim rawTag miss)).of_enc_eq
      (fun r => by rcases r with _ | (_ | _) <;> rfl)
  have subs : ComputableInPolyTime (fun r => Sum.inr (Sum.inr (subReply r)))
      (net).reply (net).reply := by
    let miss : ORsp (O := O) (B := B) (K := K) (Y := Y) := .inr (.inr (.inl none))
    let p := ComputableInPolyTime.const (encIn := party.reply) (encOut := (net).reply) miss
    let n := ComputableInPolyTime.const (encIn := raw.reply) (encOut := (net).reply) miss
    exact (ComputableInPolyTime.sumElim p (ComputableInPolyTime.sumElim n childTag)).of_enc_eq
      (fun r => by rcases r with _ | (_ | _) <;> rfl)
  exact (tag.comp (ComputableInPolyTime.fst _ _)).ite'
    (subs.comp (ComputableInPolyTime.snd _ _)) (outer.comp (ComputableInPolyTime.snd _ _))

private theorem projected_length (q : OQ (I := I) (N := N) (J := J) (X := X))
    (r : ORsp (O := O) (B := B) (K := K) (Y := Y)) :
    ((net).reply (project q r)).length ≤ ((net).reply r).length +
      ((net).reply (.inl none)).length + ((net).reply (.inr (.inr (.inl none)))).length := by
  rcases q with _ | (_ | _) <;> rcases r with _ | (_ | _)
  all_goals simp only [project, childQuery, Bool.false_eq_true, ↓reduceIte, outerReply, subReply]
  all_goals omega

private theorem composed_forward_ppt (control : WordPort Q R)
    (req : OQ (I := I) (N := N) (J := J) (X := X) → _)
    (req_ppt : ComputableInPolyTime req (net).query (net).query)
    (A : ExecAdversary 1 I O (N ⊕ RoutedNetQ 1 J X) (B ⊕ RoutedNetR K Y) Q R)
    (ha : A.IsPPT net control) : (compSim (forward req project) A).IsPPT net control := by
  have hd := forward_ppt net req project req_ppt (project_ppt party raw sub subNet)
  obtain ⟨a⟩ := ha
  obtain ⟨d⟩ := hd
  obtain ⟨c, k, hc⟩ := (net).replyDecoder.computableInPolyTime.polyBounded_length.exists_le
  let m := ((net).reply (.inl none)).length + ((net).reply (.inr (.inr (.inl none)))).length
  apply PPTCertificate.isPPT_comp_of_computableCap_nongrowing a d
    (fun p => c * (p.replyBound + 1) ^ k + m)
  · fun_prop
  · intro p q s x hx
    have run : (((forward req project) p.secParam p.corrupted).handle q).run s =
        (fun r => (project q r,s)) <$> ProbOracleComp.query (spec := netSpec _ _) (req q) := rfl
    rw [run] at hx
    erw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery] at hx
    obtain ⟨_, ha, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ha
    obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
    let v := w.take p.replyBound
    have h := projected_length party raw sub subNet q ((net).replyDecoder.decode v)
    have hdec := hc v
    change ((net).reply ((net).replyDecoder.decode v)).length ≤ c * (v.length + 1)^k at hdec
    have hpow : (v.length + 1)^k ≤ (p.replyBound + 1)^k :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (List.length_take_le ..) _) _
    change ((net).reply (project q ((net).replyDecoder.decode v))).length ≤ _
    exact h.trans (by
      dsimp only [m]
      rw [Nat.add_assoc]
      exact Nat.add_le_add_right
        (hdec.trans (Nat.mul_le_mul_left c hpow)) _)
  · intro _ _ s y _
    rw [Subsingleton.elim (α := PUnit) y.2 s]

/-- Any efficient rewrite of a child request can be lifted through a parent and
combined with the outer adversary when the relay returns the child's reply verbatim. -/
theorem compSim_rewrite_ppt (control : WordPort Q R) (req : RoutedNetQ 1 J X → RoutedNetQ 1 J X)
    (hq : ComputableInPolyTime req (child).query (child).query)
    (A : ExecAdversary 1 I O (N ⊕ RoutedNetQ 1 J X) (B ⊕ RoutedNetR K Y) Q R)
    (ha : A.IsPPT net control) :
    (compSim (hybridSim (forward req (fun _ (r : RoutedNetR K Y) => r))) A).IsPPT net control := by
  let send : OQ (I := I) (N := N) (J := J) (X := X)
    → OQ (I := I) (N := N) (J := J) (X := X) := fun q =>
    match q with
    | .inr (.inr s) => .inr (.inr (req s))
    | q => q
  let onRaw := ComputableInPolyTime.sumInl raw.query (child).query
  let onSub := (ComputableInPolyTime.sumInr raw.query (child).query).comp hq
  have hs : ComputableInPolyTime send (net).query (net).query :=
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.sumInl party.query (inner).query)
      ((ComputableInPolyTime.sumInr party.query (inner).query).comp
        (ComputableInPolyTime.sumElim onRaw onSub))).of_enc_eq
          (fun q => by rcases q with _ | (_ | _) <;> rfl)
  have lift : hybridSim (In := I) (Out := O) (NetQ := N) (NetR := B)
      (forward req (fun _ (r : RoutedNetR K Y) => r)) = forward send project := by
    funext κ C
    unfold hybridSim hybridSimMachine forward
    congr 1
    funext q s
    rcases q with _ | (_ | _) <;> rfl
  rw [lift]
  exact composed_forward_ppt party raw sub subNet control send hs A ha

end CslibFrontierTests.Crypto.UCComputational.Relay

namespace CslibFrontierTests.Crypto.UCComputational.Child

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

abbrev Word := List Bool
abbrev Result := Word × Word
abbrev Q := RoutedNetQ 1 Word Bool
abbrev R := RoutedNetR Result Bool

abbrev party := Primitive.serviceParty

@[expose] def raw : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

abbrev network := WordPort.sum party raw

@[expose] def service (inverted : Bool)
    : HybridFunctionality 1 Word Result Bool Bool Primitive.SamplePort where
  State := Bool × Bool
  init _ _ := pure (false, false)
  onInput _ w s := if s.2 then pure (none, s) else do
    let r ← ProbOracleComp.query ()
    return (some (s.1 :: w, r), (s.1, true))
  onBackdoor cmd s := pure (true, (if inverted then !cmd else cmd, s.2))

abbrev protocol (inverted : Bool) (draw : Computational.Sampler) :=
  (service inverted).close (fun κ _ => Primitive.resource (draw κ))

@[expose] def flip : Q → Q
  | .inl party => .inl party
  | .inr cmd => .inr (!cmd)

abbrev relay : ExecAdversary 1 Word Result Bool Bool Q R :=
  Relay.forward flip (fun _ r => r)

/-- Both sides initialize from the same sample law. Complementing the raw command
aligns the complete step kernels, including the spent flag and resource state. -/
theorem machine_eq (draw : Computational.Sampler) (κ : ℕ) (C : Finset (Fin 1)) :
    execMachine (protocol false draw) (dummyAdversary 1 Q R) κ C =
    execMachine (protocol true draw) relay κ C := by
  unfold execMachine Machine.comp
  congr 1
  funext q s
  rcases q with ⟨i,w⟩ | (⟨i,w⟩ | bit)
  · rfl
  · rfl
  · cases bit <;> rfl

theorem translation_exact (draw : Computational.Sampler) (C : Finset (Fin 1))
    (Z : Environment 1 Word Result Q R) (κ : ℕ) (z : Word) :
    exec (protocol false draw) (dummyAdversary 1 Q R) C Z κ z =
    exec (protocol true draw) relay C Z κ z := by
  unfold exec
  rw [machine_eq]

theorem translation_with_adversary {U V : Type} (draw : Computational.Sampler)
    (A : ExecAdversary 1 Word Result Bool Bool U V) (C : Finset (Fin 1))
    (Z : Environment 1 Word Result U V) (κ : ℕ) (z : Word) :
    (exec (protocol false draw) A C Z κ z).eval =
    (exec (protocol true draw) (compSim relay A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy (protocol false draw) A, exec_compSim, translation_exact]

private abbrev readCost : ℕ ⊕ Unit → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
private abbrev routed (inv : Bool) (κ : ℕ) (C : Finset (Fin 1)) :=
  routeCorrupt C ((service inv).toMachine κ C)

private theorem input_budget {α : Type} (inv : Bool) (κ : ℕ) (C : Finset (Fin 1))
    (i : Fin 1) (w : Word) (s : Bool × Bool)
    (next : (Option Result × (Bool × Bool)) → ProbOracleComp Primitive.SamplePort α)
    (ih : ∀ r : Option Result, OracleComp.IsCostBounded readCost (next (r,s.1,true)) 0) :
    OracleComp.IsCostBounded readCost
      ((((service inv).toMachine κ C).handle (.inl (i,w))).run s >>= next)
      (if s.2 then 0 else 1) := by
  rcases s with ⟨h, _ | _⟩
  · exact .liftBind (.inr ()) _ 0 (fun r => ih (some (h :: w, r)))
  · exact ih none

/-- Any continuation, including one driven by future adversarial commands, can
read the private word at most once from a fresh state and zero times from a spent state. -/
private theorem read_budget_from {α : Type} (inv : Bool) (κ : ℕ) (C : Finset (Fin 1))
    (p : ProbOracleComp (execSpec 1 Word Result Q R) α) (s : Bool × Bool) :
    OracleComp.IsCostBounded readCost ((routed inv κ C).runFrom p s) (if s.2 then 0 else 1) := by
  induction p using OracleComp.induction generalizing s with
  | pure a => exact .pure _ _
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rw [Machine.runFrom_bind (routed inv κ C) _ cont s, Machine.runFrom_call (routed inv κ C) q s]
    cases q with
    | inl k =>
      change OracleComp.IsCostBounded _ ((do
        let x ← (do let a ← ProbOracleComp.sample (ProbComp.unifFin k); pure (a,s))
        (routed inv κ C).runFrom (cont x.1) x.2)) _
      simp only [bind_assoc, pure_bind]
      exact .liftBind (.inl k) _ _ (fun a => ih a s)
    | inr q =>
      rcases q with ⟨i,w⟩ | ⟨i,w⟩ | c
      · simp only [Machine.handler, OracleComp.sumHandler, routed]
        erw [routeCorrupt_handle_inl]
        by_cases h : i ∈ C
        · simp only [h, ↓reduceIte]
          exact ih none s
        · simp only [h, ↓reduceIte]
          exact input_budget inv κ C i w s _ (fun r => ih r (s.1,true))
      · simp only [Machine.handler, OracleComp.sumHandler, routed]
        erw [routeCorrupt_handle_inr_inl]
        by_cases h : i ∈ C
        · simp only [h, ↓reduceIte]
          erw [bind_map_left]
          exact input_budget inv κ C i w s
            (fun x => (routed inv κ C).runFrom (cont (.inl x.1)) x.2)
            (fun r => ih (.inl r) (s.1,true))
        · simp only [h, ↓reduceIte]
          exact ih (.inl none) s
      · exact ih (.inr true) (if inv then !c else c, s.2)

theorem private_reads {α : Type} (inv : Bool) (κ : ℕ) (C : Finset (Fin 1))
    (p : ProbOracleComp (execSpec 1 Word Result Q R) α) :
    OracleComp.IsCostBounded (Sum.elim (fun _ : ℕ => 0) (fun _ : Unit => 1))
      ((routeCorrupt C ((service inv).toMachine κ C)).link p) 1 := by
  change OracleComp.IsCostBounded readCost (ProbOracleComp.sample (pure (false,false)) >>= fun s =>
    Prod.fst <$> (routed inv κ C).runFrom p s) 1
  rw [ProbOracleComp.sample_pure, pure_bind, OracleComp.isCostBounded_map_iff]
  exact read_budget_from inv κ C p (false,false)

theorem flip_ppt : ComputableInPolyTime flip network.query network.query := by
  exact (ComputableInPolyTime.sumElim (ComputableInPolyTime.sumInl party.query encBool)
    ((ComputableInPolyTime.sumInr party.query encBool).comp
      (ComputableInPolyTime.of_finite Bool.not (encIn := encBool) (encOut := encBool)))).of_enc_eq
    (fun q => by cases q <;> rfl)

theorem relay_ppt : relay.IsPPT network network :=
  Relay.forward_ppt network _ _ flip_ppt (ComputableInPolyTime.snd _ _)

/-- Request translation at the child interface preserves all the caller's state. -/
theorem compSim_child_relay_ppt {U V : Type} (control : WordPort U V)
    (A : ExecAdversary 1 Word Result Bool Bool U V) (ha : A.IsPPT network control) :
    (compSim relay A).IsPPT network control := by
  apply Machine.IsPPTFamily.comp_of_replyBounded_subsingleton ha relay_ppt _
    (fun _ _ => inferInstanceAs (Subsingleton PUnit))
  obtain ⟨L, poly, fit⟩ := Machine.isReplyBounded_id (n := 1) (WordInterface.net network)
  exact ⟨L, poly, fun p q s x hx => fit p (flip q) s x hx⟩

/-- The same cost certificate applies to the literal simulator after one parent lift. -/
theorem compSim_relay_ppt {I O N B U V : Type} (outerParty : WordPort (Fin 1 × I) (Option O))
    (outerRaw : WordPort N B) (control : WordPort U V)
    (A : ExecAdversary 1 I O (N ⊕ Q) (B ⊕ R) U V)
    (ha : A.IsPPT (Computational.outerNetPort outerParty outerRaw party raw) control) :
    (compSim (hybridSim relay) A).IsPPT
      (Computational.outerNetPort outerParty outerRaw party raw) control :=
  Relay.compSim_rewrite_ppt outerParty outerRaw party raw control flip flip_ppt A ha

private abbrev stateEncoding := encProd encBool encBool
private abbrev stateDecoder := Decoder.pair Decoder.bool Decoder.bool
private def stateCodec : WordCodec (Bool × Bool) :=
  ⟨stateEncoding, stateDecoder.decode, stateDecoder.decode_enc⟩
private abbrev iE := WordInterface.protocol party raw
private abbrev X := PPTParam 1 × (iE.Channel × Word) × Word
private noncomputable abbrev eX := encHandlerCall (encPPTParam 1) (encFinite iE.Channel) encBits
private abbrev decode (x : X) := stateDecoder.decode x.2.2
private abbrev payload (x : X) := (party.queryDecoder.decode x.2.1.2).2
private abbrev setting (inverted : Bool) (x : X) :=
  if inverted then !(raw.queryDecoder.decode x.2.1.2) else raw.queryDecoder.decode x.2.1.2

/-- Both bits survive across activations, and the encoded state always has the same length.
Only a fresh party input performs a private read. It writes the entire permitted prefix. -/
theorem service_ppt (inverted : Bool) :
    Machine.IsPPTFamily (service inverted).toMachine Primitive.sampleWire
      (WordInterface.protocol party raw) := by
  let query := fun x : X => List.take x.1.replyBound <$>
    ProbOracleComp.query (spec := fun _ : Primitive.sampleWire.Channel × Word => Word)
      ((),encUnit ())
  let send := fun (x : X) (r : Word) =>
    (party.reply (some ((decode x).1 :: payload x, r)), stateEncoding ((decode x).1, true))
  let spent := fun x : X => (party.reply none, stateEncoding (decode x))
  let set := fun x : X => (raw.reply true, stateEncoding (setting inverted x, (decode x).2))
  let branches : iE.Channel → X → FunctionOracleComp Primitive.sampleWire.Channel (Word × Word)
    | .inl () => fun x => if (decode x).2 then pure (spent x) else send x <$> query x
    | .inr () => fun x => pure (set x)
  have hs : ComputableInPolyTime decode eX stateEncoding :=
    stateDecoder.computableInPolyTime.comp (by unfold eX encHandlerCall; fun_prop)
  have stored := (ComputableInPolyTime.fst encBool encBool).comp hs
  have used := (ComputableInPolyTime.snd encBool encBool).comp hs
  have word : ComputableInPolyTime (fun x : X => x.2.1.2) eX encBits := by
    unfold eX encHandlerCall; fun_prop
  have hp : ComputableInPolyTime payload eX encBits :=
    ((ComputableInPolyTime.snd (encFinEnum (Fin 1)) encBits).comp
      party.queryDecoder.computableInPolyTime).comp word
  have cmd : ComputableInPolyTime (setting inverted) eX encBool := by
    exact (ComputableInPolyTime.of_finite (fun b : Bool => if inverted then !b else b)
      (encIn := encBool) (encOut := encBool)).comp (raw.queryDecoder.computableInPolyTime.comp word)
  have spentP : ComputableInPolyTime spent eX (encProd encBits encBits) :=
    (ComputableInPolyTime.const (party.reply none)).prod hs.encoding_comp
  have setP : ComputableInPolyTime set eX (encProd encBits encBits) :=
    (ComputableInPolyTime.const (raw.reply true)).prod (cmd.prod used).encoding_comp
  have tagged := ComputableInPolyTime.bitsCons stored hp
  have hreply := ((ComputableInPolyTime.optionSome (encProd encBits encBits)).comp
    ((tagged.comp (ComputableInPolyTime.fst eX encBits)).prod
      (ComputableInPolyTime.snd eX encBits))).encoding_comp
  have sendP : ComputableInPolyTime (fun x : X × Word => send x.1 x.2)
      (encProd eX encBits) (encProd encBits encBits) :=
    hreply.prod (((stored.prod (ComputableInPolyTime.const true)).encoding_comp).comp
      (ComputableInPolyTime.fst eX encBits))
  have readP : IsOraclePPTOn eX encBits query := IsOraclePPTOn.query_take () (.const _) (by
    unfold eX encHandlerCall; fun_prop)
  have channel : ComputableInPolyTime (fun x : X => x.2.1.1) eX (encFinite iE.Channel) := by
    unfold eX encHandlerCall; fun_prop
  have runP := IsOraclePPTOn.finite_cases (branch := branches) channel (by
    rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · exact IsOraclePPTOn.cond used spentP.isPPTOn.isOraclePPTOn (readP.map_with sendP)
    · exact setP.isPPTOn.isOraclePPTOn)
  refine ⟨{ codec := fun _ _ => stateCodec
            init := (ComputableInPolyTime.const (encIn := encPPTParam 1) (encOut := encBits)
              (stateEncoding (false,false))).isPPTOn
            handle := ?_
            normalize := stateDecoder.computableInPolyTime.encoding_comp.comp
              (ComputableInPolyTime.snd (encPPTParam 1) encBits)
            growth _ _ := 0
            growth_poly := PolyBounded.const 0
            preserve := ?_ }⟩
  · refine runP.congr fun x σ o t => ?_
    rcases x with ⟨p, ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩, sw⟩
    · rcases h : stateDecoder.decode sw with ⟨b,usedBit⟩
      cases usedBit <;>
        simp [wordHandle, service, HybridFunctionality.toMachine, iE, WordInterface.protocol,
          WordInterface.sum, WordInterface.net, branches, stateCodec, spent, send, payload,
          decode, query, StateT.run, ProbOracleComp.lowerWith, WordInterface.lowerQuery,
          Primitive.sampleWire, Decoder.bits, ProbOracleComp.simulate_query, Functor.map_map,
          ProbOracleComp.simulate_pure, h] <;> rfl
    · rfl
  · intro p rq s out hout
    obtain ⟨y,_,rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
    rcases s with ⟨(_|_), (_|_)⟩ <;> rcases y.2 with ⟨(_|_), (_|_)⟩ <;> rfl

end CslibFrontierTests.Crypto.UCComputational.Child

end
