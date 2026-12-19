/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-!
# Tests for `CslibFrontier.Tactic.RealizeOraclePPT`

Behavioral and regression tests for `@[oracle_ppt]` and `realize_oracle_ppt`:
1. Checked before/after boilerplate compression on realistic stateful `StateT` + `dec_structure`
   oracle handlers and bounded `List.mapM` oracle programs.
2. `StateT` monad normalization (`get`, `set`, `modify`, `modifyGet`, `StateT.lift`, `liftM`, `ite`,
   `dite`, `cond`, `Option.elim`, `Sum.elim`), finite-inductive multi-channel `finite_cases`
   dispatch, stateful/stateless substitution (`runState`, `OracleComp.interpret`,
   `cachedSamplerOracle`, `ProbOracleComp.simulate`, `renameQuery`, guarded queries,
   `singleOracle`, `memoize`).
3. Bounded oracle loops (`OracleComp.replicate`, `List.mapM`, `List.foldlM` over finite and
   bounded-growth accumulators, `Fin.foldlM`, `OracleComp.iterate`).
4. Framed `enc_structure` / `dec_structure` records inside unopened namespaces, irrefutable
   structure match flattening, `PartialDecoder.decode`, and `let`-sharing AST verification.
5. `OracleCodec` (`id`, `bitString`, `withOp`, `sum`, `comap`, `queryWord`, `toWord`,
   `functionOracle`, `adapt`) and big-endian `Byte` / `FixedBytes` codecs.
6. Scoped `@[oracle_ppt]` / `@[local oracle_ppt]` / `@[scoped oracle_ppt]` attribute registration,
   unused-hint rejection, and `#guard_msgs` diagnostic checks on invalid attribute targets.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Tactic.RealizeOraclePPT

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

/-! ### 1. Checked before/after compression tests -/

/-- State record for a stateful oracle handler in the before/after comparison. -/
private structure SessionState where
  seen : Bool
  lastTag : List Bool

private dec_structure encSessionState decSessionState : SessionState where
  seen : Decoder.bool,
  lastTag : Decoder.bits

/-- Framed request record decoded inside the stateful oracle handler. -/
private structure TaggedRequest where
  cap : ℕ
  payload : List Bool

private dec_structure encTaggedRequest decTaggedRequest : TaggedRequest where
  cap : Decoder.unary,
  payload : Decoder.bits

/-- Realistic stateful `StateT` oracle handler decoding a framed request, branching on state,
performing a capped external query, updating state, and re-encoding the resulting record. -/
private noncomputable def statefulTaggedHandler (n : ℕ) (req : Unit × List Bool) :
    StateT SessionState (FunctionOracleComp Unit) (List Bool) := do
  let parsed := decTaggedRequest.decode req.2
  let st ← get
  if st.seen then
    modify fun s : SessionState => { s with lastTag := parsed.payload ++ s.lastTag }
    return encSessionState { seen := true, lastTag := parsed.payload }
  else
    let ans ← liftM (List.take (n + parsed.cap) <$>
      (ProbOracleComp.query ((), parsed.payload ++ st.lastTag) :
        FunctionOracleComp Unit (List Bool)))
    set ({ seen := true, lastTag := ans } : SessionState)
    return encSessionState { seen := true, lastTag := ans }

/-- Manual proof certifying `statefulTaggedHandler` without `realize_oracle_ppt` (baseline). -/
private theorem statefulTaggedHandler_manual :
    IsOraclePPTOn (encHandlerCall encUnary encUnit encSessionState)
      (encProd encBits encSessionState)
      (fun ⟨n, req, st⟩ => statefulTaggedHandler n req st) := by
  have hrun : ∀ p : ℕ × (Unit × List Bool) × SessionState,
      statefulTaggedHandler p.1 p.2.1 p.2.2 =
        let parsed := decTaggedRequest.decode p.2.1.2
        if p.2.2.seen then
          pure (encSessionState { seen := true, lastTag := parsed.payload },
            { p.2.2 with lastTag := parsed.payload ++ p.2.2.lastTag })
        else
          (List.take (p.1 + parsed.cap) <$>
            ProbOracleComp.query ((), parsed.payload ++ p.2.2.lastTag)) >>= fun ans =>
              pure (encSessionState { seen := true, lastTag := ans },
                { seen := true, lastTag := ans }) := by
    rintro ⟨n, req, st⟩
    change (statefulTaggedHandler n req).run st = _
    simp only [statefulTaggedHandler, StateT.run_bind, StateT.run_get, pure_bind,
      StateT.run_modify, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
      monadLift_self, bind_assoc,
      Cslib.Tactic.RealizeOraclePPT.Internal.stateT_run_ite]
  refine IsOraclePPTOn.of_eq ?_ (fun p => (hrun p).symm)
  have hdec : ComputableInPolyTime
      (fun p : ℕ × (Unit × List Bool) × SessionState => decTaggedRequest.decode p.2.1.2)
      (encHandlerCall encUnary encUnit encSessionState) encTaggedRequest := by
    unfold encHandlerCall
    realize_ppt
  refine IsOraclePPTOn.preprocess
    (input := encHandlerCall encUnary encUnit encSessionState)
    (middle := encProd (encHandlerCall encUnary encUnit encSessionState) encTaggedRequest)
    (prepare := fun p => (p, decTaggedRequest.decode p.2.1.2))
    (program := fun q =>
      if q.1.2.2.seen then
        pure (encSessionState { seen := true, lastTag := q.2.payload },
          { q.1.2.2 with lastTag := q.2.payload ++ q.1.2.2.lastTag })
      else
        (List.take (q.1.1 + q.2.cap) <$>
          ProbOracleComp.query ((), q.2.payload ++ q.1.2.2.lastTag)) >>= fun ans =>
            pure (encSessionState { seen := true, lastTag := ans },
              { seen := true, lastTag := ans }))
    ?_ (ComputableInPolyTime.id'.prod hdec)
  dsimp only [encHandlerCall]
  refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  refine IsOraclePPTOn.bind_with (middle := encBits) ?_ (by realize_ppt)
  refine IsOraclePPTOn.query_take_with (opEncoding := encUnit)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-- Same `statefulTaggedHandler` certificate in a single `realize_oracle_ppt` call. -/
private theorem statefulTaggedHandler_auto :
    IsOraclePPTOn (encHandlerCall encUnary encUnit encSessionState)
      (encProd encBits encSessionState)
      (fun ⟨n, req, st⟩ => statefulTaggedHandler n req st) := by
  realize_oracle_ppt [statefulTaggedHandler]

/-- Realistic bounded batch-query oracle program with private coins. -/
private noncomputable def batchQueryProgram (n : ℕ) (xs : List (List Bool)) :
    FunctionOracleComp Unit (List (List Bool)) :=
  xs.mapM fun x => do
    let r ← ProbOracleComp.sample (BitString.sampleList n)
    let ans ← List.take n <$> ProbOracleComp.query ((), x ++ r)
    return r ++ ans

/-- Manual proof certifying `batchQueryProgram` without `realize_oracle_ppt` (baseline). -/
private theorem batchQueryProgram_manual :
    IsOraclePPTOn (encProd encUnary (encList encBits)) (encList encBits)
      (fun p => batchQueryProgram p.1 p.2) := by
  unfold batchQueryProgram
  refine IsOraclePPTOn.mapMWith (ComputableInPolyTime.snd encUnary (encList encBits)) ?_
  refine IsOraclePPTOn.bind_with (middle := encBits)
    (IsPPTOn.isOraclePPTOn (by realize_ppt)) ?_
  refine IsOraclePPTOn.bind_with (middle := encBits) ?_ (by realize_ppt)
  refine IsOraclePPTOn.query_take_with (opEncoding := encUnit)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-- Same `batchQueryProgram` certificate in a single `realize_oracle_ppt` call. -/
private theorem batchQueryProgram_auto :
    IsOraclePPTOn (encProd encUnary (encList encBits)) (encList encBits)
      (fun p => batchQueryProgram p.1 p.2) := by
  realize_oracle_ppt [batchQueryProgram]

/-! ### 2. `StateT` handlers, stateful/stateless substitution, and channel routing -/

/-- Open `StateT` handler exercising `get`, `set`, `modify`, `modifyGet`, `StateT.lift`, `liftM`,
`dite`, `cond`, `Option.elim`, and `Sum.elim` in one `realize_oracle_ppt` call. -/
example :
    IsOraclePPTOn
      (encProd encUnary (encProd (encSum (encSilentOption encBits) encBool) encBool))
      (encProd encBits encBool)
      (fun p =>
        (do
          let prev ← get
          let old ← modifyGet fun s => (s, !s)
          match p.2.1 with
          | .inl opt =>
            opt.elim
              (do
                set (prev && old)
                StateT.lift (ProbOracleComp.sample (BitString.sampleList p.1)))
              (fun w => do
                let ans ← liftM (List.take p.1 <$>
                  (ProbOracleComp.query ((), w) : FunctionOracleComp Unit (List Bool)))
                if _ : w.length ≤ p.1 then
                  modify fun s => s && decide (w.length ≤ p.1)
                  pure (ans ++ w)
                else
                  pure ans)
          | .inr flag =>
            cond flag
              (StateT.lift (ProbOracleComp.sample (BitString.sampleList p.1)))
              (pure [prev, old]) :
          StateT Bool (FunctionOracleComp Unit) (List Bool)).run p.2.2) := by
  realize_oracle_ppt

/-- Closed `StateT` handler over `ProbComp` with `get`, `set`, `modify`, `liftM`, and branching. -/
example :
    IsPPTOn (encProd encUnary (encProd encBits encBool)) (encProd encBits encBool)
      (fun p =>
        (do
          let st ← get
          if st then
            let r ← liftM (BitString.sampleList p.1)
            set false
            return r ++ p.2.1
          else
            modify not
            return p.2.1 :
          StateT Bool ProbComp (List Bool)).run p.2.2) := by
  realize_oracle_ppt

/-- Two-channel finite nullary inductive operation tag for testing automatic `finite_cases`. -/
private inductive TwoChannelOp : Type
  | challenge
  | verify
  deriving DecidableEq

private instance : Finite TwoChannelOp :=
  Finite.of_equiv Bool
    { toFun := fun b => if b then .challenge else .verify
      invFun := fun | .challenge => true | .verify => false
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun o => by cases o <;> rfl }

/-- Multi-channel open handler dispatched automatically via `IsOraclePPTOn.finite_cases`. -/
private noncomputable def twoChannelHandler (n : ℕ) (req : TwoChannelOp × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  match req with
  | (.challenge, w) => List.take n <$> ProbOracleComp.query ((), true :: w)
  | (.verify, w) => do
      let r ← ProbOracleComp.sample (BitString.sampleList n)
      return w ++ r

/-- Multi-channel closed handler dispatched automatically via `IsPPTOn.finite_cases`. -/
private noncomputable def closedTwoChannelHandler (n : ℕ) (req : TwoChannelOp × List Bool) :
    ProbComp (List Bool) :=
  match req with
  | (.challenge, _) => BitString.sampleList n
  | (.verify, w) => pure (false :: w)

/-- Open stateless `OracleComp.interpret` over a two-channel adversary, automatically resolving
`operationEncoding`, `finite_cases`, and the local adversary certificate. -/
example (A : ℕ → FunctionOracleComp TwoChannelOp Bool)
    (hA : IsOraclePPTOn encUnary encBool A) :
    IsOraclePPTOn encUnary encBool (fun n =>
      OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (twoChannelHandler n))
        (A n)) := by
  realize_oracle_ppt [twoChannelHandler]

/-- Closed stateless `ProbOracleComp.run` against a multi-channel handler (`finite_cases`). -/
example (A : ℕ → FunctionOracleComp TwoChannelOp Bool)
    (hA : IsOraclePPTOn encUnary encBool A) :
    IsPPTOn encUnary encBool (fun n => (A n).run (closedTwoChannelHandler n)) := by
  realize_oracle_ppt [closedTwoChannelHandler]

/-- Closed finite-state `runState` and `cachedSamplerOracle` substitution. -/
example (A : ℕ → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnary encBool A) :
    IsPPTOn encUnary (encProd encBool encBool) (fun n =>
      ((A n).runState fun req => do
        let st ← get
        let r ← liftM (BitString.sampleList n)
        set (!st)
        return if req.2.isEmpty then r else r ++ req.2).run false) := by
  realize_oracle_ppt

example (A : ℕ → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnary encBool A) :
    IsPPTOn encUnary (encProd encBool (encMemoCache encBits encBits)) (fun n =>
      ((A n).runState fun req =>
        cachedSamplerOracle (fun w => decide (w.length ≤ n)) (BitString.sampleList n) req.2).run
        []) := by
  realize_oracle_ppt

/-- Open finite-state `OracleComp.interpret` with a `StateT` handler. -/
example (A : ℕ → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnary encBool A) :
    IsOraclePPTOn encUnary (encProd encBool encBool) (fun n =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun req : Unit × List Bool => (do
            let st ← get
            let ans ← StateT.lift (List.take n <$>
              (ProbOracleComp.query ((), st :: req.2) : FunctionOracleComp Unit (List Bool)))
            set (!st)
            return ans : StateT Bool (FunctionOracleComp Unit) (List Bool))))
        (A n)).run false) := by
  realize_oracle_ppt

/-- Channel routing (`singleOracle`), relabeling (`renameQuery`), guarded queries, and `memoize`
(both open and closed). -/
example (A : ℕ → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnary encBool A) :
    IsOraclePPTOn encUnary encBool (fun n =>
      ProbOracleComp.simulate
        (fun req : TwoChannelOp × List Bool =>
          if decide (req.2.length ≤ n) then ProbOracleComp.query (req.1, req.2) else pure [])
        (ProbOracleComp.simulate (renameQuery (fun _ : Unit => TwoChannelOp.challenge))
          (A n))) := by
  realize_oracle_ppt

example (A : ℕ → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnary encBool A) :
    IsOraclePPTOn encUnary encBool (fun n =>
      FunctionOracleComp.singleOracle TwoChannelOp.verify (A n)) := by
  realize_oracle_ppt

example :
    IsOraclePPTOn (encProd encUnary (encProd encBits (encList (encProd encBits encBits))))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun p => memoize (fun q => List.take p.1 <$> ProbOracleComp.query ((), q))
        p.2.1 p.2.2) := by
  realize_oracle_ppt

example :
    IsPPTOn (encProd encUnary (encProd encBits (encList (encProd encBits encBits))))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun p => memoize (fun _ => BitString.sampleList p.1) p.2.1 p.2.2) := by
  realize_oracle_ppt

/-! ### 3. Bounded oracle loops -/

/-- `OracleComp.replicate` (both `encList` and `encBits`), `List.mapM` (`mapMWith` and
`mapM_query_take`), `List.foldlM` (finite and bounded-growth), `Fin.foldlM`, and
`OracleComp.iterate`. -/
example :
    IsOraclePPTOn encUnary (encProd (encList encBits) encBits) (fun n => do
      let words ← OracleComp.replicate n (List.take n <$> ProbOracleComp.query ((), []))
      let bits ← OracleComp.replicate n
        ((fun w => !w.isEmpty) <$> (List.take n <$> ProbOracleComp.query ((), [])))
      return (words, bits)) := by
  realize_oracle_ppt

example :
    IsOraclePPTOn (encProd encUnary (encList encBits)) (encList encBits) (fun p =>
      p.2.mapM fun q => List.take p.1 <$> ProbOracleComp.query ((), q)) := by
  realize_oracle_ppt

example :
    IsOraclePPTOn (encProd encUnary (encList encBits)) encBool (fun p =>
      p.2.foldlM
        (fun acc q => do
          let ans ← List.take p.1 <$> ProbOracleComp.query ((), acc :: q)
          return acc ^^ !ans.isEmpty)
        false) := by
  realize_oracle_ppt

/-- Bounded-growth `List.foldlM` over an unbounded `List Bool` accumulator, discharging the
`PolyBounded` side obligation automatically from a local step-growth hypothesis. -/
example (step : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool))
    (hstep : IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun ⟨n, acc, x⟩ => step n acc x))
    (hgrowth : ∀ n acc x next, next ∈ OracleComp.support (step n acc x) →
      (encBits next).length ≤ (encBits acc).length + n) :
    IsOraclePPTOn (encProd encUnary (encList encBits)) encBits (fun p =>
      p.2.foldlM (step p.1) []) := by
  realize_oracle_ppt

example :
    IsOraclePPTOn encUnary encBool (fun n =>
      Fin.foldlM 4
        (fun acc (i : Fin 4) => do
          let ans ← List.take n <$> ProbOracleComp.query ((), acc :: [decide (i.val < 2)])
          return acc ^^ !ans.isEmpty)
        false) := by
  realize_oracle_ppt

example :
    IsOraclePPTOn encUnary encBool (fun n =>
      OracleComp.iterate n
        (fun acc => do
          let ans ← List.take n <$> ProbOracleComp.query ((), [acc])
          return !ans.isEmpty)
        false) := by
  realize_oracle_ppt

/-! ### 4. Framed `enc_structure`, `dec_structure`, `PartialDecoder`, and `let`-sharing -/

namespace UnopenedRecord

/-- Framed structure declared inside a namespace that is NOT opened at the call site. -/
private structure WirePacket where
  active : Bool
  nonce : List Bool
  count : ℕ

private dec_structure encWirePacket decWirePacket : WirePacket where
  active : Decoder.bool,
  nonce : Decoder.bits,
  count : Decoder.unary

end UnopenedRecord

/-- Constructing, projecting, irrefutably destructuring (`let ⟨a, w, k⟩ := ...`), total-decoding,
and partial-decoding a `dec_structure` from an unopened namespace inside an oracle program. -/
private theorem unopenedRecordSharedCert :
    IsOraclePPTOn (encProd encUnary encBits) (encSilentOption UnopenedRecord.encWirePacket)
      (fun p =>
        let pkt := UnopenedRecord.decWirePacket.decode p.2
        let strict := (PartialDecoder.ofDecoder UnopenedRecord.decWirePacket).decode p.2
        strict.elim (pure none) fun rec =>
          let ⟨flag, nonce, cnt⟩ := rec
          if flag && pkt.active then do
            let ans ← List.take (p.1 + cnt + pkt.count) <$>
              ProbOracleComp.query ((), nonce ++ pkt.nonce)
            return some { active := true, nonce := ans, count := cnt + 1 }
          else
            return none) := by
  realize_oracle_ppt

/-- Recursively count raw AST occurrences of constant `target` without DAG deduplication. -/
private meta def countConstOccurrences (target : Lean.Name) : Lean.Expr → Nat
  | .const n _ => if n == target then 1 else 0
  | .app f a => countConstOccurrences target f + countConstOccurrences target a
  | .lam _ d b _ | .forallE _ d b _ =>
    countConstOccurrences target d + countConstOccurrences target b
  | .letE _ t v b _ =>
    countConstOccurrences target t + countConstOccurrences target v +
      countConstOccurrences target b
  | .mdata _ b | .proj _ _ b => countConstOccurrences target b
  | _ => 0

-- Verify `unopenedRecordSharedCert` shares the reused `pkt` decoding via `IsOraclePPTOn.preprocess`
-- rather than duplicating `Decoder.computableInPolyTime` for all three uses of `pkt`.
run_meta do
  let info ← Lean.getConstInfo ``unopenedRecordSharedCert
  let some val := info.value? (allowOpaque := true)
    | throwError "missing unopenedRecordSharedCert proof term"
  let preCount := countConstOccurrences ``IsOraclePPTOn.preprocess val
  let decCount := countConstOccurrences ``Decoder.computableInPolyTime val
  if preCount == 0 then
    throwError "expected unopenedRecordSharedCert to share via IsOraclePPTOn.preprocess"
  if decCount != 1 then
    throwError "expected exactly 1 Decoder.computableInPolyTime occurrence, found {decCount}"

/-! ### 5. `OracleCodec` and big-endian byte/bitstring codecs -/

/-- `OracleCodec.bitString`, `withOp`, `sum`, `comap`, `queryWord`, and `toWord` (with `ite` and
`Option.elim` pushed through `toWord`). -/
example :
    IsOraclePPTOn (encProd encUnary (encSilentOption (encBitString 4))) (encBitString 4)
      (fun p =>
        (OracleCodec.bitString 4).toWord (fun _ => 4) (fun _ w => (Decoder.bitString 4).decode w)
          (p.2.elim
            (ProbOracleComp.sample ((Decoder.bitString 4).decode <$> BitString.sampleList 4))
            (fun q =>
              if p.1 == 0 then ProbOracleComp.query q
              else do
                let r ← ProbOracleComp.query q
                return r))) := by
  realize_oracle_ppt

example :
    ComputableInPolyTime
      (fun x : (Bool × Cslib.BitString 4) ⊕ (Unit × List Bool) =>
        ((OracleCodec.withOp Bool (OracleCodec.bitString 4)).sum (OracleCodec.id Unit)).encodeQuery
          x)
      (encSum (encProd encBool (encBitString 4)) (encProd encUnit encBits))
      (encProd (encSum encBool encUnit) encBits) := by
  realize_oracle_ppt

example :
    ComputableInPolyTime
      (fun req : Unit × List Bool =>
        let c := (OracleCodec.bitString 4).comap (Equiv.refl _) (fun _ => Function.Embedding.refl _)
        c.decodeQuery req)
      (encProd encUnit encBits) (encSilentOption (encBitString 4)) := by
  realize_oracle_ppt

/-- Default-free `OracleCodec.functionOracle` (open & closed, stateful & stateless) and
`OracleCodec.adapt` (`run`, `runState`, `interpret`). -/
example (A : ℕ → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnary encBool A) :
    IsPPTOn encUnary (encProd encBool encBool) (fun n =>
      (((OracleCodec.bitString 4).adapt (A n)).runState
        (fun q : Cslib.BitString 4 => do
          let st ← get
          set (!st)
          if st then return q
          else liftM ((Decoder.bitString 4).decode <$> BitString.sampleList 4))).run false) := by
  realize_oracle_ppt

example (A : ℕ → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnary encBool A) :
    IsPPTOn encUnary encBool (fun n =>
      ((OracleCodec.bitString 4).adapt (A n)).run
        (fun _ => (Decoder.bitString 4).decode <$> BitString.sampleList 4)) := by
  realize_oracle_ppt

example (A : ℕ → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnary encBool A) :
    IsOraclePPTOn encUnary (encProd encBool encBool) (fun n =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun q : Cslib.BitString 4 => (do
            let st ← get
            let ans ← StateT.lift ((OracleCodec.bitString 4).queryWord
              (fun _ => 4) (fun _ w => (Decoder.bitString 4).decode w) q)
            set (!st)
            return ans : StateT Bool (FunctionOracleComp Unit) (Cslib.BitString 4))))
        ((OracleCodec.bitString 4).adapt (A n))).run false) := by
  realize_oracle_ppt

/-- Big-endian `Byte` and `FixedBytes` serialization inside an oracle-PPT query builder. -/
example (encByte : Byte ↪ List Bool) (encBlock : FixedBytes 4 ↪ List Bool) :
    IsOraclePPTOn (encProd encUnary (encProd encBlock encByte)) encBits (fun p => do
      let prefixBits := bytesToBitsBE (p.2.1.toList ++ [p.2.2]) ++ byteBitsBE p.2.2
      List.take p.1 <$> ProbOracleComp.query ((), prefixBits)) := by
  realize_oracle_ppt

/-! ### 6. Custom `@[oracle_ppt]` scoping, unused-hint rejection, and error guards -/

namespace CustomOracleRules

/-- Custom helper oracle program registered via `@[scoped oracle_ppt]`. -/
private noncomputable def taggedQuery (n : ℕ) (w : List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  List.take n <$> ProbOracleComp.query ((), true :: w)

@[scoped oracle_ppt]
private theorem isOraclePPT_taggedQuery : IsOraclePPT encBits taggedQuery := by
  realize_oracle_ppt [taggedQuery]

/-- Custom helper pure function registered via `@[scoped oracle_ppt]`. -/
private def padTag (w : List Bool) : List Bool :=
  false :: w

@[scoped oracle_ppt]
private theorem computableInPolyTime_padTag :
    ComputableInPolyTime padTag encBits encBits := by
  realize_oracle_ppt [padTag]

end CustomOracleRules

/-- Before opening `scoped CustomOracleRules`, `taggedQuery` and `padTag` are opaque to
`realize_oracle_ppt`; after opening it, both are resolved automatically without `[hints]`. -/
example :
    IsOraclePPTOn (encProd encUnary encBits) encBits (fun p =>
      CustomOracleRules.taggedQuery p.1 (CustomOracleRules.padTag p.2)) := by
  fail_if_success realize_oracle_ppt
  realize_oracle_ppt [CustomOracleRules.taggedQuery, CustomOracleRules.padTag]

section OpenScopedCustom

open scoped CustomOracleRules

example :
    IsOraclePPTOn (encProd encUnary encBits) encBits (fun p => do
      let a ← CustomOracleRules.taggedQuery p.1 (CustomOracleRules.padTag p.2)
      let b ← CustomOracleRules.taggedQuery p.1 a
      return b) := by
  realize_oracle_ppt

end OpenScopedCustom

/-- Unused `[hints]` fail loudly, matching `realize_ppt`. -/
example : IsOraclePPTOn (Operation := Unit) encBits encBits (fun w => pure w) := by
  fail_if_success realize_oracle_ppt [CustomOracleRules.padTag]
  realize_oracle_ppt

-- Tagging a non-certificate theorem with `@[oracle_ppt]` emits a clear diagnostic error.
/-- error: `@[oracle_ppt]`: `invalidOraclePptTarget` must conclude `IsOraclePPTOn`, `IsOraclePPT`, `IsPPTOn`, `IsPPT`, or `ComputableInPolyTime`, got
  True -/
#guard_msgs in
@[local oracle_ppt]
private theorem invalidOraclePptTarget : True := trivial

/-! ### 7. Regression tests for metavariable and assignment guards -/

/-- `tryFiniteCases` instantiates `tagEnc` when `htag` is certified polymorphically (e.g.
`if b then ctor₁ else ctor₂`), avoiding leaked metavariables. -/
example :
    IsOraclePPTOn (Operation := Unit) encBool encBool (fun b =>
      match (if b then TwoChannelOp.challenge else TwoChannelOp.verify) with
      | .challenge => pure true
      | .verify => pure false) := by
  realize_oracle_ppt

/-- `solveSubgoals` verifies `isDefEq (inferType enc) ty` before assigning an `opEncoding`
parameter, so a rule with a non-`List Bool` embedding (`Bool ↪ ℕ`) backtracks cleanly without a
kernel type mismatch. -/
private noncomputable def badOpEncProg (b : Bool) : FunctionOracleComp Unit Bool :=
  pure b

section BadOpEncRule

@[local oracle_ppt]
private theorem badOpEncRule (opEncoding : Bool ↪ ℕ) :
    IsOraclePPTOn (Operation := Unit) encBool encBool badOpEncProg := by
  cases opEncoding true <;> exact ComputableInPolyTime.id'.isOraclePPTOn

example : IsOraclePPTOn (Operation := Unit) encBool encBool badOpEncProg := by
  fail_if_success realize_oracle_ppt
  realize_oracle_ppt [badOpEncProg]

end BadOpEncRule

/-- `tryOracleSumElim` rejects an undetermined branch encoding (`encR : ℕ ↪ List Bool`) instead of
leaking an unassigned metavariable into the kernel proof term. -/
example :
    IsOraclePPTOn (Operation := Unit) encBool encBool (fun b =>
      Sum.elim (fun x => pure x) (fun (_ : ℕ) => pure false) (Sum.inl (β := ℕ) b)) := by
  fail_if_success realize_oracle_ppt
  exact ComputableInPolyTime.id'.isOraclePPTOn

end CslibFrontierTests.Tactic.RealizeOraclePPT
