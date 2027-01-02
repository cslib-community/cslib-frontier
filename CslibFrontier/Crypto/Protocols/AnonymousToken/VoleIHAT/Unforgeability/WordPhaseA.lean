/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Unforgeability.WordDefs
public import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Phase-A Word Realization and Coupling for VOLE-IHAT Salted-UOV Forgers

Defines shared word-level type abbreviations, the stateful Phase-A word program
(`wordPhaseAProg`), its uniform strict oracle-PPT certificate (`isOraclePPTOn_wordPhaseA`), and
its exact `PMF` coupling (`phaseA_runWith_bind_eq`) to typed `def2SaltedForgerStep`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT.Internal

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.AnonymousToken
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Shared Word-Reduction Type Abbreviations & Lazy-Cache Helpers -/

/-- Typed `Def2ForgerState` specialized to `W` at parameter `n`. -/
abbrev WForgerSt (W : WordVoleIhatBundle) (n : ℕ) :=
  Def2ForgerState (List Bool) (List Bool) (List Bool) (List Bool)
    (BitString (W.comLen n)) (BitString (W.saltLen n)) (List Bool)
    (BitString (W.sys.targetLen n)) (BitString (W.nfLen n))

/-- Typed `(comCache, deriveCache)` pair specialized to `W` at parameter `n`. -/
abbrev WCaches (W : WordVoleIhatBundle) (n : ℕ) :=
  List (List Bool × BitString (W.comLen n)) ×
    List ((List Bool × List Bool × ℕ) × BitString (W.nfLen n))

/-- Typed `extReply` spec specialized to `W` at parameter `n`. -/
abbrev WExtSpec (W : WordVoleIhatBundle) (n : ℕ) :=
  extReply (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n)) (List Bool)
    (BitString (W.sys.targetLen n)) (BitString (W.nfLen n))

/-- Typed `Def2Tuple` specialized to `W` at parameter `n`. -/
abbrev WTuple (W : WordVoleIhatBundle) (n : ℕ) :=
  Def2Tuple (voleIhatTypes (List Bool) (List Bool) (List Bool) (List Bool)
    (BitString (W.comLen n)) (BitString (W.saltLen n)) (List Bool) (List Bool)
    (BitString (W.nfLen n)) (List Bool))

/-- Encode a typed salted-UOV forgery output to `WordSaltedForgerOut`. -/
abbrev encOutWord (W : WordVoleIhatBundle) (n : ℕ) :
    ((BitString (W.comLen n) × List Bool) × (BitString (W.saltLen n) × Option (List Bool))) →
      WordSaltedForgerOut :=
  fun ((c, ctx), (r, s?)) =>
    ((encBitString (W.comLen n) c, ctx), (encBitString (W.saltLen n) r, s?))

/-- Decode a `WordDef2Tuple` into a typed `WTuple W n`. -/
abbrev toTypedTuple (W : WordVoleIhatBundle) (n : ℕ) : WordDef2Tuple → WTuple W n :=
  WordDef2Tuple.toTyped (comLen := W.comLen n) (saltLen := W.saltLen n) (W.nfLen n)

/-- Word-level lazy RO lookup-or-sample helper using `BitString.sampleList k`. -/
@[expose] noncomputable def wordLazyLookupOrSample {α : Type} [BEq α] (k : ℕ) (q : α)
    (cache : List (α × List Bool)) : ProbComp (List Bool × List (α × List Bool)) :=
  match cache.lookup q with
  | some y => pure (y, cache)
  | none => do
    let y ← BitString.sampleList k
    return (y, (q, y) :: cache)

lemma lookup_map_inj {α β γ δ : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (g : γ → δ) (l : List (α × γ)) (x : α) :
    (l.map fun p => (f p.1, g p.2)).lookup (f x) = (l.lookup x).map g := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : x = k
    · subst h
      simp
    · have hne : f x ≠ f k := fun heq => h (hf heq)
      simp [beq_false_of_ne h, beq_false_of_ne hne, ih]

private lemma contains_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (x : α) :
    (l.map f).contains (f x) = l.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨a, ha, heq⟩ => hf heq ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩

private lemma eval_bitString_sampleList_eq_map (k : ℕ) :
    ProbComp.eval (BitString.sampleList k) =
      (PMF.uniformOfFintype (BitString k)).map (encBitString k) :=
  BitString.eval_sampleList k

lemma bind_eval_wordLazyLookupOrSample {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (k : ℕ) (q : α) (cache : List (α × BitString k))
    (g : List Bool × List (α × List Bool) → PMF β) :
    (ProbComp.eval (wordLazyLookupOrSample k q
      (cache.map fun p => (p.1, encBitString k p.2)))).bind g =
    (ProbComp.eval (lazyLookupOrSample q cache)).bind fun (v, c') =>
      g (encBitString k v, c'.map fun p => (p.1, encBitString k p.2)) := by
  dsimp only [lazyLookupOrSample, wordLazyLookupOrSample]
  have hlk : (cache.map fun p => (p.1, encBitString k p.2)).lookup q =
      (@List.lookup _ _ instBEqOfDecidableEq q cache).map (encBitString k) := by
    simpa only [id_eq] using
      @lookup_map_inj α α _ _ instBEqOfDecidableEq _ _ _ id Function.injective_id
        (encBitString k) cache q
  rw [hlk]
  cases @List.lookup _ _ instBEqOfDecidableEq q cache with
  | some y => simp [ProbComp.eval_pure]
  | none =>
    simp only [Option.map_none, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      eval_bitString_sampleList_eq_map, pmf_norm, Function.comp_def]
    rfl

private lemma encBitString_default (k : ℕ) :
    encBitString k (default : BitString k) = List.replicate k false := by
  apply List.ext_getElem
  · simp [encBitString_apply]
  · intro i hi _
    simp [encBitString_apply]

lemma eval_decide_target_eq (W : WordVoleIhatBundle) (n : ℕ) (pkStar pre : List Bool)
    (tagVal : BitString (W.sys.targetLen n)) :
    decide ((W.toParams n).sys.eval pkStar pre = tagVal) =
      decide (W.sys.eval n pkStar pre = encBitString (W.sys.targetLen n) tagVal) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  dsimp only [WordVoleIhatBundle.toParams, UOV.HashAndSign.WordTrapdoorPreimageSystem.toTyped]
  constructor
  · intro h
    simpa only [encBitString_apply, BitString.ofFn_ofList (W.sys.eval_length n pkStar pre)] using
      congrArg (encBitString (W.sys.targetLen n)) h
  · intro h
    apply (encBitString (W.sys.targetLen n)).injective
    simpa only [encBitString_apply, BitString.ofFn_ofList (W.sys.eval_length n pkStar pre)] using h

lemma wordLazyLookupOrSample_len_le {α : Type} [BEq α]
    (encA : α ↪ List Bool) (k : ℕ) (q : α) (cache : List (α × List Bool))
    {r : List Bool × List (α × List Bool)}
    (hr : r ∈ (ProbComp.eval (wordLazyLookupOrSample k q cache)).support) :
    (encList (encProd encA encBits) r.2).length ≤
      (encList (encProd encA encBits) cache).length + (4 * (encA q).length + 2 * k + 8) := by
  dsimp only [wordLazyLookupOrSample] at hr
  cases hlk : cache.lookup q with
  | some y =>
    supp_cases hr [hlk]
    exact Nat.le_add_right _ _
  | none =>
    supp_cases hr [hlk, BitString.eval_sampleList, BitString.mem_support_uniformList_iff]
      with ⟨y, hy, rfl⟩
    enc_len

private lemma wordLazyLookupOrSample_growth {α : Type} [BEq α] [LawfulBEq α]
    (encA : α ↪ List Bool) (k : ℕ) (q : α) (cache : List (α × List Bool))
    (hCache : ∀ e ∈ cache, e.2.length = k) {r : List Bool × List (α × List Bool)}
    (hr : r ∈ (ProbComp.eval (wordLazyLookupOrSample k q cache)).support) :
    r.1.length = k ∧ (∀ e ∈ r.2, e.2.length = k) ∧
      (encList (encProd encA encBits) r.2).length ≤
        (encList (encProd encA encBits) cache).length + (4 * (encA q).length + 2 * k + 8) := by
  have hlen := wordLazyLookupOrSample_len_le encA k q cache hr
  dsimp only [wordLazyLookupOrSample] at hr
  cases hlk : cache.lookup q with
  | some y =>
    supp_cases hr [hlk]
    obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hlk
    exact ⟨hCache (q, y) (by simp [hlist]), hCache, hlen⟩
  | none =>
    supp_cases hr [hlk, BitString.eval_sampleList, BitString.mem_support_uniformList_iff]
      with ⟨y, hy, rfl⟩
    exact ⟨hy, List.forall_mem_cons.mpr ⟨hy, hCache⟩, hlen⟩

lemma run_interpret_step_growth {Op Ext α S : Type}
    (encS : S ↪ List Bool)
    (h : Op × List Bool → S → FunctionOracleComp Ext (List Bool × S))
    {lenB g : ℕ}
    (hStep : ∀ q s, q.2.length ≤ lenB → ∀ r ∈ OracleComp.support (h q s),
      (encS r.2).length ≤ (encS s).length + g)
    {p : FunctionOracleComp Op α} {qB : ℕ}
    (hq : p.IsQueryBounded qB) (hlen : p.QueriesSatisfy fun q => q.2.length ≤ lenB)
    (s : S) {res : α × S}
    (hres : res ∈ OracleComp.support ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) h)
      p).run s)) :
    (encS res.2).length ≤ (encS s).length + qB * g := by
  classical
  let hSum :=
    OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) h
  induction p generalizing qB s with
  | pure a =>
    simp only [OracleComp.support] at hres
    rw [hres]
    exact Nat.le_add_right _ _
  | liftBind op cont ih =>
    rcases IsCostBounded.liftBind_iff.mp hq with ⟨h1le, hCont⟩
    rcases IsCostBounded.liftBind_iff.mp hlen with ⟨hLen1, hLenCont⟩
    rcases op with m | q
    · change res ∈ OracleComp.support (do
        let x ← ProbOracleComp.sample (ProbComp.unifFin m)
        (OracleComp.interpret hSum (cont x)).run s) at hres
      rw [OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hres
      obtain ⟨x, _, htail⟩ := hres
      exact ih x (by simpa using hCont x) (by simpa [ProbOracleComp.QueriesSatisfy,
        OracleComp.QueriesSatisfy] using hLenCont x) s htail
    · have hql : q.2.length ≤ lenB := of_not_not fun hlt => by simp [hlt] at hLen1
      change res ∈ OracleComp.support (do
        let r ← h q s
        (OracleComp.interpret hSum (cont r.1)).run r.2) at hres
      rw [OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hres
      obtain ⟨r, hr, htail⟩ := hres
      have h1 := hStep q s hql r hr
      have h2 := ih r.1 (by simpa using hCont r.1) (by
        simpa [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy, hql] using
          hLenCont r.1) r.2 htail
      have hmul : (qB - 1) * g + g = qB * g :=
        (Nat.add_one_mul _ _).symm.trans (by rw [Nat.sub_add_cancel (by simpa using h1le)])
      omega

lemma output_length_le_of_mem_support_interpret {Op Ext α β S : Type} [DecidableEq Op]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {prog : α → FunctionOracleComp Op β} (hppt : IsOraclePPTOn encA encB prog) :
    ∃ c d, ∀ (h : Op × List Bool → S → FunctionOracleComp Ext (List Bool × S))
      (a : α) (s : S) (res : β × S),
      res ∈ OracleComp.support ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          h) (prog a)).run s) →
      (encB res.1).length ≤ c * ((encA a).length + 1) ^ d := by
  obtain ⟨c, d, hlen⟩ := hppt.length_le
  refine ⟨c, d, fun h a s res hres => ?_⟩
  obtain ⟨EState, oracle, e₀, e₁, hrun⟩ :=
    (ProbOracleComp.mem_support_iff_exists (hne := fun _ => ⟨[]⟩)).mp hres
  rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
  change (res, e₁) ∈ (ProbOracleComp.runWith oracle
    ((ProbOracleComp.simulateState h (prog a)).run s) e₀).support at hrun
  rw [ProbOracleComp.runWith_simulateState (handler := h) (prog a) s oracle e₀,
    PMF.mem_support_map_iff] at hrun
  obtain ⟨⟨out, s', e'⟩, hmem, heq⟩ := hrun
  exact (congrArg (fun p => p.1.1) heq) ▸ hlen a (S × EState) _ (s, e₀) (s', e') out hmem

/-! ### Phase-A Word State, Verifier Wrapper, and Handler -/

/-- State of the word-level realizing handler for Phase A of `def2SaltedForger` and
`def2SaltedForgerSharp`. -/
structure WordForgerState where
  /-- Encoded simulator state word. -/
  simState : List Bool
  /-- Issuer anchor table (`none` marks the embedded challenge key). -/
  anchors : List (List Bool × Option (List Bool))
  /-- Honest-issue metadata `(pk, ctxIss)`. -/
  honMeta : List (List Bool × List Bool)
  /-- Pairs `(com, ctxIss)` signed under the challenge key. -/
  signedAtStar : List (List Bool × List Bool)
  /-- Recorded `Tag` input-output pairs observed during Phase A. -/
  tagLog : List (((List Bool × List Bool) × List Bool) × List Bool)
  /-- Lazy cache for `Com` queries. -/
  comCache : List (List Bool × List Bool)
  /-- Lazy cache for `Derive` queries. -/
  deriveCache : List ((List Bool × List Bool × ℕ) × List Bool)
  /-- Lazy cache for honest-client `nfHon` queries. -/
  nfHonCache : List ((ℕ × List Bool × ℕ) × List Bool)

/-- Framed word encoding for `WordForgerState`. -/
enc_structure encWordForgerState : WordForgerState where
  simState : encBits,
  anchors : (encList (encProd encBits (encSilentOption encBits))),
  honMeta : (encList (encProd encBits encBits)),
  signedAtStar : (encList (encProd encBits encBits)),
  tagLog : (encList (encProd (encProd (encProd encBits encBits) encBits) encBits)),
  comCache : (encList (encProd encBits encBits)),
  deriveCache : (encList (encProd (encProd encBits (encProd encBits encNat)) encBits)),
  nfHonCache : (encList (encProd (encProd encNat (encProd encBits encNat)) encBits))

attribute [fun_prop] encWordForgerState_simState_polyTime encWordForgerState_anchors_polyTime
  encWordForgerState_honMeta_polyTime encWordForgerState_signedAtStar_polyTime
  encWordForgerState_tagLog_polyTime encWordForgerState_comCache_polyTime
  encWordForgerState_deriveCache_polyTime encWordForgerState_nfHonCache_polyTime
  encWordForgerState_mk_polyTime

/-- Injectively encode a typed `WForgerSt W n` into a `WordForgerState`. -/
@[expose] def encodeForgerState (W : WordVoleIhatBundle) (n : ℕ) (st : WForgerSt W n) :
    WordForgerState where
  simState := st.simState
  anchors := st.anchors
  honMeta := st.honMeta
  signedAtStar := st.signedAtStar.map fun (c, ctx) => (encBitString (W.comLen n) c, ctx)
  tagLog := st.tagLog.map fun (((c, ctx), r), t) =>
    (((encBitString (W.comLen n) c, ctx), encBitString (W.saltLen n) r),
      encBitString (W.sys.targetLen n) t)
  comCache := st.comCache.map fun (k, c) => (k, encBitString (W.comLen n) c)
  deriveCache := st.deriveCache.map fun (kcc, nf) => (kcc, encBitString (W.nfLen n) nf)
  nfHonCache := st.nfHonCache.map fun (hcc, nf) => (hcc, encBitString (W.nfLen n) nf)

lemma signedAtStar_contains_eq (W : WordVoleIhatBundle) (n : ℕ) (st : WForgerSt W n)
    (c ctx : List Bool) :
    (encodeForgerState W n st).signedAtStar.contains (normalizeBits (W.comLen n) c, ctx) =
      st.signedAtStar.contains (BitString.ofList (W.comLen n) c, ctx) := by
  have hInj : Function.Injective (fun p : BitString (W.comLen n) × List Bool =>
      (encBitString (W.comLen n) p.1, p.2)) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((encBitString (W.comLen n)).injective h.1) h.2
  simpa only [encodeForgerState, encBitString_ofList_eq_normalizeBits] using
    contains_map_inj hInj st.signedAtStar (BitString.ofList (W.comLen n) c, ctx)

/-- Word-level `runVerifySimH` input `(n, inst, pf, simState)`. -/
private structure WordVerifySimIn where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Word-encoded redemption instance. -/
  inst : WordRedeemInst
  /-- Encoded proof word. -/
  pf : List Bool
  /-- Encoded simulator state word. -/
  simState : List Bool

/-- Framed word encoding for `WordVerifySimIn`. -/
private enc_structure encWordVerifySimIn : WordVerifySimIn where
  secParam : encUnary, inst : encWordRedeemInst, pf : encBits, simState : encBits

attribute [fun_prop] encWordVerifySimIn_secParam_polyTime encWordVerifySimIn_inst_polyTime
  encWordVerifySimIn_pf_polyTime encWordVerifySimIn_simState_polyTime encWordVerifySimIn_mk_polyTime

/-- Execute deterministic `W.vithVerify` against `W.simH` on `WordVerifySimIn`. -/
private noncomputable def wordVerifySimH (W : WordVoleIhatBundle) (inp : WordVerifySimIn) :
    ProbComp (Bool × List Bool) :=
  let h : List Bool → StateT (List Bool) ProbComp (List Bool) := fun hq =>
    StateT.mk fun s =>
      (fun ((y, _), s') => (y, s')) <$> W.simH inp.secParam hq s
  (OracleComp.interpret h (W.vithVerify inp.secParam inp.inst inp.pf)).run inp.simState

/-- Express `ProbOracleComp.sample (wordVerifySimH W inp)` as an open `OracleComp.interpret`
against `liftDetVerify` (reused by both `isPPTOn_wordVerifySimH` and `wordVerifySimH_growth`). -/
private lemma wordVerifySimH_eq_interpret (W : WordVoleIhatBundle) (inp : WordVerifySimIn) :
    let hSim : Unit × List Bool → List Bool → FunctionOracleComp Empty (List Bool × List Bool) :=
      fun (_, hq) s =>
        (fun ((y, _), s') => (y, s')) <$> ProbOracleComp.sample (W.simH inp.secParam hq s)
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) hSim)
      (liftDetVerify (W.vithVerify inp.secParam inp.inst inp.pf))).run inp.simState =
      ProbOracleComp.sample (wordVerifySimH W inp) := by
  intro hSim
  let hP : List Bool → StateT (List Bool) ProbComp (List Bool) := fun hq =>
    StateT.mk fun s => (fun ((y, _), s') => (y, s')) <$> W.simH inp.secParam hq s
  let hSum :=
    OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) hSim
  change (OracleComp.interpret hSum (liftDetVerify (W.vithVerify inp.secParam inp.inst inp.pf))).run
      inp.simState =
    ProbOracleComp.sample
      ((OracleComp.interpret hP (W.vithVerify inp.secParam inp.inst inp.pf)).run inp.simState)
  generalize W.vithVerify inp.secParam inp.inst inp.pf = v
  generalize inp.simState = s
  induction v generalizing s with
  | pure b => rfl
  | liftBind q cont ih =>
    change (hSim ((), q) s >>= fun r => (OracleComp.interpret hSum (liftDetVerify (cont r.1))).run
        r.2) =
      ProbOracleComp.sample (hP q s >>= fun r => (OracleComp.interpret hP (cont r.1)).run r.2)
    dsimp only [hSim, hP, StateT.run, StateT.mk]
    rw [ProbOracleComp.sample_bind, ProbOracleComp.sample_map, bind_map_left, bind_map_left]
    exact congrArg (Bind.bind (ProbOracleComp.sample (W.simH inp.secParam q s)))
      (funext fun ((y, _), s') => ih y s')

/-- `wordVerifySimH` is uniform strict PPT. -/
private theorem isPPTOn_wordVerifySimH (W : WordVoleIhatBundle) :
    IsPPTOn encWordVerifySimIn (encProd encBool encBits) (wordVerifySimH W) := by
  obtain ⟨cH, dH, hHGrowth⟩ := W.simH_growth
  have _ := W.simH_ppt
  let hSim : WordVerifySimIn → Unit × List Bool → List Bool →
      FunctionOracleComp Empty (List Bool × List Bool) := fun inp (_, hq) s =>
    (fun ((y, _), s') => (y, s')) <$> ProbOracleComp.sample (W.simH inp.secParam hq s)
  have hHandler : IsOraclePPTOn (encHandlerCall encWordVerifySimIn encUnit encBits)
      (encProd encBits encBits) (fun ⟨inp, req, s⟩ => hSim inp req s) := by
    dsimp only [hSim, encHandlerCall]
    realize_ppt
  exact IsOraclePPTOn.isPPTOn ((W.vithVerify_ppt.run_interpret_preprocess_open_of_bounded_growth
    (input := encWordVerifySimIn) (operationEncoding := encUnit) (stateEncoding := encBits)
    (handler := hSim) (prepare := fun inp => ⟨inp.secParam, inp.inst, inp.pf⟩)
    (initial := WordVerifySimIn.simState)
    (growth := fun inp hq => cH * (inp.secParam + hq.length + 1) ^ dH)
    (by fun_prop) hHandler (by fun_prop) (fun _ _ => True) (fun _ => trivial) (by growth_poly)
    (fun inp ⟨_, hq⟩ s _ res hres => by
      refine ⟨trivial, ?_⟩
      supp_cases hres [hSim, OracleComp.support,
        ProbOracleComp.support_sample (spec := fun _ : Empty × List Bool => List Bool)]
      exact hHGrowth inp.secParam hq s _ ‹_›)).congr fun inp _ _ _ => by
        rw [wordVerifySimH_eq_interpret])

/-- State-independent polynomial state growth of `wordVerifySimH` via `run_interpret_step_growth`.
-/
private theorem wordVerifySimH_growth (W : WordVoleIhatBundle) :
    ∃ c d, ∀ inp : WordVerifySimIn, ∀ res ∈ (ProbComp.eval (wordVerifySimH W inp)).support,
      res.2.length ≤ inp.simState.length +
        c * ((encWordVerifyIn ⟨inp.secParam, inp.inst, inp.pf⟩).length + 1) ^ d := by
  obtain ⟨cH, dH, hH⟩ := W.simH_growth
  obtain ⟨qC, qD, hqb⟩ := W.vithVerify_ppt.query_bounds
  have hPoly : PolyBounded (fun p : WordVerifyIn => (encWordVerifyIn p).length)
      (fun p =>
        let Q := qC * ((encWordVerifyIn p).length + 1) ^ qD
        Q * (cH * (p.secParam + Q + 1) ^ dH)) := by
    have hSec : PolyBounded (fun p : WordVerifyIn => (encWordVerifyIn p).length)
        (fun p => p.secParam) :=
      PolyBounded.self.mono fun p => by
        simpa [encUnary_apply] using encWordVerifyIn_secParam_length_le p
    growth_poly
  obtain ⟨c, d, hcd⟩ := hPoly.exists_le
  refine ⟨c, d, fun inp res hres => ?_⟩
  have hq := hqb ⟨inp.secParam, inp.inst, inp.pf⟩
  let Q := qC * ((encWordVerifyIn ⟨inp.secParam, inp.inst, inp.pf⟩).length + 1) ^ qD
  let hSim : Unit × List Bool → List Bool → FunctionOracleComp Empty (List Bool × List Bool) :=
    fun (_, hq) s =>
      (fun ((y, _), s') => (y, s')) <$> ProbOracleComp.sample (W.simH inp.secParam hq s)
  have hG := run_interpret_step_growth encBits hSim
    (lenB := Q) (g := cH * (inp.secParam + Q + 1) ^ dH)
    (fun ⟨_, hq⟩ s hql r hr => by
      supp_cases hr [hSim, OracleComp.support,
        ProbOracleComp.support_sample (spec := fun _ : Empty × List Bool => List Bool)]
      exact (hH inp.secParam hq s _ ‹_›).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left cH
          (Nat.pow_le_pow_left (by
            dsimp only at hql
            omega) dH)) s.length))
    hq.1 hq.2 inp.simState (by
      rw [wordVerifySimH_eq_interpret W inp,
        ProbOracleComp.support_sample (spec := fun _ : Empty × List Bool => List Bool)]
      exact hres)
  simpa only [encBits_apply] using
    hG.trans (Nat.add_le_add_left (hcd ⟨inp.secParam, inp.inst, inp.pf⟩) _)

private lemma runVerifySimH_toSim_eq_wordVerifySimH (W : WordVoleIhatBundle) (n : ℕ)
    (x : RedeemInstance (List Bool) (List Bool) (List Bool) (BitString (W.nfLen n)))
    (pf s : List Bool) :
    runVerifySimH (W.toSim n) (W.toVithVerify n) x pf s =
      wordVerifySimH W ⟨n, WordRedeemInst.ofTyped (W.nfLen n) x, pf, s⟩ := by
  dsimp only [runVerifySimH, wordVerifySimH, WordVoleIhatBundle.toVithVerify]
  refine congrArg (fun h : List Bool → StateT (List Bool) ProbComp (List Bool) =>
      (OracleComp.interpret h (W.vithVerify n (WordRedeemInst.ofTyped (W.nfLen n) x) pf)).run s)
    (funext fun hq => congrArg StateT.mk (funext fun st => ?_))
  rw [WordVoleIhatBundle.toSim, map_eq_pure_bind]
  rfl

/-- Caller context `(n, pkStar, aStar)` for the Phase-A word handler. -/
private structure PhaseACaller where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Challenge public key word. -/
  pkStar : List Bool
  /-- Embedded challenge anchor slot index. -/
  aStar : ℕ

/-- Framed word encoding for `PhaseACaller`. -/
private enc_structure encPhaseACaller : PhaseACaller where
  secParam : encUnary, pkStar : encBits, aStar : encUnary

attribute [fun_prop] encPhaseACaller_secParam_polyTime encPhaseACaller_pkStar_polyTime
  encPhaseACaller_aStar_polyTime encPhaseACaller_mk_polyTime

/-- Polynomial-time check for `validPolicyList (W.validPK n) (W.maxAnchorsCap n) P`. -/
private lemma computableInPolyTime_validPolicyList (W : WordVoleIhatBundle) :
    ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => validPolicyList (W.validPK p.1) (W.maxAnchorsCap p.1) p.2)
      (encProd encUnary (encList encBits)) encBool := by
  have _ := W.validPK_poly
  have _ := W.maxAnchorsCap_poly
  have hEq : (fun p : ℕ × List (List Bool) =>
        validPolicyList (W.validPK p.1) (W.maxAnchorsCap p.1) p.2) =
      fun p => !p.2.isEmpty && decide p.2.Nodup && p.2.all (W.validPK p.1) &&
        (W.maxAnchorsCap p.1).elim true fun cap => decide (p.2.length ≤ cap) := by
    funext p
    unfold validPolicyList
    cases W.maxAnchorsCap p.1 <;> rfl
  rw [hEq]
  have _ : ComputableInPolyTime (fun p : ℕ × List (List Bool) => decide p.2.Nodup)
      (encProd encUnary (encList encBits)) encBool :=
    ComputableInPolyTime.decide_nodup_bits (by polytime)
  polytime

/-- Word-level realizing handler for Phase A (`A.prog n` interpreted through `def2SaltedForgerStep`
and `saltedForgerToWordQuery`). -/
private noncomputable def wordPhaseAHandler (W : WordVoleIhatBundle) (recordTagOnNone : Bool)
    (caller : PhaseACaller) (req : Unit × List Bool) (st : WordForgerState) :
    FunctionOracleComp Bool (List Bool × WordForgerState) :=
  let n := caller.secParam
  let pkStar := caller.pkStar
  let aStar := caller.aStar
  match wordRomDef2QueryDecoder.decode req.2 with
  | .inl hq => do
    let ((y, _), s') ← ProbOracleComp.sample (W.simH n hq st.simState)
    return (y, { st with simState := s' })
  | .inr (.inl (.inl k)) => do
    let (c, cc) ← ProbOracleComp.sample (wordLazyLookupOrSample (W.comLen n) k st.comCache)
    return (c, { st with comCache := cc })
  | .inr (.inl (.inr (.inl (c, salt, ctx)))) => do
    let cN := normalizeBits (W.comLen n) c
    let rN := normalizeBits (W.saltLen n) salt
    let w ← List.take (W.sys.targetLen n) <$>
      ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
        (true, encProd encBits encBits (encProd encBits encBits (cN, ctx), rN))
    let t := normalizeBits (W.sys.targetLen n) w
    return (t, { st with tagLog := (((cN, ctx), rN), t) :: st.tagLog })
  | .inr (.inl (.inr (.inr (k, ctx, ctr)))) =>
    if ctr < W.maxCtr n then do
      let (nf, dc) ← ProbOracleComp.sample
        (wordLazyLookupOrSample (W.nfLen n) (k, ctx, ctr) st.deriveCache)
      return (nf, { st with deriveCache := dc })
    else pure (List.replicate (W.nfLen n) false, st)
  | .inr (.inr (.inl ())) =>
    if st.anchors.length = aStar then
      pure (pkStar, { st with anchors := st.anchors ++ [(pkStar, none)] })
    else do
      let kp ← ProbOracleComp.sample (W.sys.keyGen n)
      return (kp.1, { st with anchors := st.anchors ++ [(kp.1, some kp.2)] })
  | .inr (.inr (.inr (.inl (i, ctxIss, c)))) =>
    match st.anchors[i]? with
    | none => pure (encSilentOption (encProd encBits encBits) none, st)
    | some entry =>
      match entry.2 with
      | none => do
        let cN := normalizeBits (W.comLen n) c
        let w ← List.take (W.sigCap n) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
            (false, encProd encBits encBits (cN, ctxIss))
        let parsed := UOV.HashAndSign.parseSaltedSigWord (W.saltLen n) w
        match parsed.2 with
        | some s =>
          let log' := (((cN, ctxIss), parsed.1), W.sys.eval n entry.1 s) :: st.tagLog
          return (encSilentOption (encProd encBits encBits) (some (parsed.1, s)),
            { st with signedAtStar := (cN, ctxIss) :: st.signedAtStar, tagLog := log' })
        | none =>
          if recordTagOnNone then do
            let tw ← List.take (W.sys.targetLen n) <$>
              ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
                (true, encProd encBits encBits (encProd encBits encBits (cN, ctxIss), parsed.1))
            let t := normalizeBits (W.sys.targetLen n) tw
            let log' := (((cN, ctxIss), parsed.1), t) :: st.tagLog
            return (encSilentOption (encProd encBits encBits) none,
              { st with signedAtStar := (cN, ctxIss) :: st.signedAtStar, tagLog := log' })
          else
            return (encSilentOption (encProd encBits encBits) none,
              { st with signedAtStar := (cN, ctxIss) :: st.signedAtStar })
      | some sk => do
        let cN := normalizeBits (W.comLen n) c
        let rN ← ProbOracleComp.sample (BitString.sampleList (W.saltLen n))
        let tw ← List.take (W.sys.targetLen n) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
            (true, encProd encBits encBits (encProd encBits encBits (cN, ctxIss), rN))
        let t := normalizeBits (W.sys.targetLen n) tw
        let s? ← ProbOracleComp.sample (W.sys.invert n sk t)
        return (encSilentOption (encProd encBits encBits) (s?.map (rN, ·)),
          { st with tagLog := (((cN, ctxIss), rN), t) :: st.tagLog })
  | .inr (.inr (.inr (.inr (.inl (i, ctxIss))))) =>
    match st.anchors[i]? with
    | none => pure ([], st)
    | some (pkI, _) => pure ([], { st with honMeta := st.honMeta ++ [(pkI, ctxIss)] })
  | .inr (.inr (.inr (.inr (.inr reqR)))) =>
    match st.honMeta[reqR.honIdx]? with
    | none => pure (encSilentOption (encProd encBits encBits) none, st)
    | some (pkI, ctxIss) =>
      if validPolicyList (W.validPK n) (W.maxAnchorsCap n) reqR.policy &&
          decide (pkI ∈ reqR.policy) &&
          (decide (1 ≤ reqR.bound) && decide (reqR.bound ≤ W.maxCtr n)) &&
          decide (reqR.ctr < reqR.bound) then do
        let (nf, nc) ←
          if reqR.honIdx < W.qHon n then
            if reqR.ctr < W.maxCtr n then
              ProbOracleComp.sample
                (wordLazyLookupOrSample (W.nfLen n) (reqR.honIdx, reqR.ctxRed, reqR.ctr)
                  st.nfHonCache)
            else pure (List.replicate (W.nfLen n) false, st.nfHonCache)
          else pure (List.replicate (W.nfLen n) false, st.nfHonCache)
        let x : WordRedeemInst := ⟨reqR.policy, nf, ctxIss, reqR.ctxRed, reqR.chal, reqR.bound⟩
        let (pf?, s₁) ← ProbOracleComp.sample (W.simP n x st.simState)
        match pf? with
        | none =>
          return (encSilentOption (encProd encBits encBits) none,
            { st with simState := s₁, nfHonCache := nc })
        | some pf => do
          let (_, s₂) ← ProbOracleComp.sample (wordVerifySimH W ⟨n, x, pf, s₁⟩)
          return (encSilentOption (encProd encBits encBits) (some (nf, pf)),
            { st with simState := s₂, nfHonCache := nc })
      else pure (encSilentOption (encProd encBits encBits) none, st)

/-- `wordPhaseAHandler` is uniform strict oracle PPT in `(caller, req, st)`. -/
private theorem isOraclePPTOn_wordPhaseAHandler (W : WordVoleIhatBundle) (recordTagOnNone : Bool) :
    IsOraclePPTOn (encHandlerCall encPhaseACaller encUnit encWordForgerState)
      (encProd encBits encWordForgerState)
      (fun ⟨caller, req, st⟩ => wordPhaseAHandler W recordTagOnNone caller req st) := by
  have _ := W.comLen_poly
  have _ := W.saltLen_poly
  have _ := W.nfLen_poly
  have _ := W.sigCap_poly
  have _ := W.maxCtr_poly
  have _ := W.qHon_poly
  have _ := W.simP_ppt
  have _ := W.simH_ppt
  have _ := isPPTOn_wordVerifySimH W
  have _ := computableInPolyTime_validPolicyList W
  unfold wordPhaseAHandler wordLazyLookupOrSample
  realize_ppt

/-- State invariant preserved by every Phase-A handler step. -/
private def phaseAInv (W : WordVoleIhatBundle) (n Q pkCap : ℕ) (st : WordForgerState) : Prop :=
  (∀ e ∈ st.anchors, e.1.length ≤ pkCap) ∧ (∀ e ∈ st.honMeta, e.2.length ≤ Q) ∧
    (∀ e ∈ st.nfHonCache, e.2.length = W.nfLen n)

/-- Per-step simulator state growth cap for Phase-A queries. -/
private def phaseASimCap (W : WordVoleIhatBundle) (cH dH cP dP cV dV n Q pkCap : ℕ) : ℕ :=
  let xCap := 16 * (Q + W.nfLen n + pkCap) + 64
  cH * (n + Q + 1) ^ dH + cP * (n + xCap + 1) ^ dP +
    cV * (4 * (n + xCap + cP * (n + xCap + 1) ^ dP) + 32) ^ dV

/-- Combined per-step encoded-state growth bound for `wordPhaseAHandler`. -/
private def phaseAStepBound (W : WordVoleIhatBundle) (n Q pkCap simCap : ℕ) : ℕ :=
  64 * (Q + pkCap + simCap + W.comLen n + W.saltLen n + W.nfLen n + W.sys.targetLen n) + 256

/-- Simulator-tail state-invariant and encoded-length growth bound for the `honestRedeem` branch of
`wordPhaseAHandler`. -/
private lemma wordPhaseA_redeemTail_growth (W : WordVoleIhatBundle) {kC kD cH dH cP dP cV dV : ℕ}
    (hP : ∀ n x s res, res ∈ (ProbComp.eval (W.simP n x s)).support →
      res.2.length ≤ s.length + cP * (n + (encWordRedeemInst x).length + 1) ^ dP ∧
      (encSilentOption encBits res.1).length ≤ cP * (n + (encWordRedeemInst x).length + 1) ^ dP)
    (hV : ∀ inp : WordVerifySimIn, ∀ res ∈ (ProbComp.eval (wordVerifySimH W inp)).support,
      res.2.length ≤ inp.simState.length +
        cV * ((encWordVerifyIn ⟨inp.secParam, inp.inst, inp.pf⟩).length + 1) ^ dV)
    (a : PhaseACaller) (Q : ℕ) (st : WordForgerState) (reqR : WordRedeemReq) (ctxIss : List Bool)
    (hReqLen : (encWordRedeemReq reqR).length ≤ Q) (hctxIss : ctxIss.length ≤ Q)
    (nf : List Bool) (nc : List ((ℕ × List Bool × ℕ) × List Bool)) :
    let pkCap := a.pkStar.length + kC * (a.secParam + 1) ^ kD
    let simCap := phaseASimCap W cH dH cP dP cV dV a.secParam Q pkCap
    (∀ e ∈ st.anchors, e.1.length ≤ pkCap) → (∀ e ∈ st.honMeta, e.2.length ≤ Q) →
    nf.length = W.nfLen a.secParam → (∀ e ∈ nc, e.2.length = W.nfLen a.secParam) →
    (encList (encProd (encProd encNat (encProd encBits encNat)) encBits) nc).length ≤
      (encList (encProd (encProd encNat (encProd encBits encNat)) encBits) st.nfHonCache).length +
        (4 * Q + 2 * W.nfLen a.secParam + 16) →
    ∀ res' ∈ OracleComp.support (do
      let x : WordRedeemInst := ⟨reqR.policy, nf, ctxIss, reqR.ctxRed, reqR.chal, reqR.bound⟩
      let (pf?, s₁) ← ProbOracleComp.sample (spec := fun _ : Bool × List Bool => List Bool)
        (W.simP a.secParam x st.simState)
      match pf? with
      | none =>
        return (encSilentOption (encProd encBits encBits) none,
          { st with simState := s₁, nfHonCache := nc })
      | some pf => do
        let (_, s₂) ← ProbOracleComp.sample (spec := fun _ : Bool × List Bool => List Bool)
          (wordVerifySimH W ⟨a.secParam, x, pf, s₁⟩)
        return (encSilentOption (encProd encBits encBits) (some (nf, pf)),
          { st with simState := s₂, nfHonCache := nc })),
      phaseAInv W a.secParam Q pkCap res'.2 ∧
      (encWordForgerState res'.2).length ≤
        (encWordForgerState st).length + phaseAStepBound W a.secParam Q pkCap simCap := by
  intro pkCap simCap hAnch hHon hnf hnc hncLen res' hres'
  let xCap := 16 * (Q + W.nfLen a.secParam + pkCap) + 64
  simp only [encWordRedeemReq_apply, length_encProd, encBits_apply] at hReqLen
  have hxL : (encWordRedeemInst
      ⟨reqR.policy, nf, ctxIss, reqR.ctxRed, reqR.chal, reqR.bound⟩).length ≤ xCap := by
    dsimp only [xCap]
    enc_len [encWordRedeemInst_apply]
  supp_cases hres' [OracleComp.support,
    ProbOracleComp.support_sample (spec := fun _ : Bool × List Bool => List Bool)]
  rename_i ps hps htail
  have hP1 := hP a.secParam _ st.simState _ hps
  have hSimP := Nat.mul_le_mul_left cP
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left hxL a.secParam) 1) dP)
  cases hp : ps.1 with
  | none =>
    simp only [hp] at htail
    supp_cases htail [OracleComp.support]
    exact ⟨⟨hAnch, hHon, hnc⟩, by
      dsimp only [simCap, phaseASimCap, phaseAStepBound, xCap] at hSimP ⊢
      enc_len [encWordForgerState_apply]⟩
  | some pf =>
    simp only [hp] at htail
    supp_cases htail [OracleComp.support,
      ProbOracleComp.support_sample (spec := fun _ : Bool × List Bool => List Bool)]
    have hV1 := hV ⟨a.secParam, _, _, _⟩ _ ‹_›
    have hPfLen : pf.length + 1 ≤ cP * (a.secParam + xCap + 1) ^ dP := by
      simpa [hp, encOption_some, encBits_apply] using hP1.2.trans hSimP
    have hVIn : (encWordVerifyIn ⟨a.secParam,
        ⟨reqR.policy, nf, ctxIss, reqR.ctxRed, reqR.chal, reqR.bound⟩, pf⟩).length + 1 ≤
        4 * (a.secParam + xCap + cP * (a.secParam + xCap + 1) ^ dP) + 32 := by
      enc_len [encWordVerifyIn_apply]
    have hSimV := Nat.mul_le_mul_left cV (Nat.pow_le_pow_left hVIn dV)
    exact ⟨⟨hAnch, hHon, hnc⟩, by
      dsimp only [simCap, phaseASimCap, phaseAStepBound, xCap] at hV1 hSimP hSimV ⊢
      enc_len [encWordForgerState_apply]⟩

/-- `issue` branch of `wordPhaseAHandler_step_growth`. -/
private lemma wordPhaseA_issue_growth (W : WordVoleIhatBundle) (recordTagOnNone : Bool)
    (a : PhaseACaller) (Q pkCap simCap : ℕ) (raw : List Bool) (i : ℕ) (ctxIss c : List Bool)
    (hd : wordRomDef2QueryDecoder.decode raw = .inr (.inr (.inr (.inl (i, ctxIss, c)))))
    (hctx : ctxIss.length ≤ Q) (st : WordForgerState)
    (hInv : phaseAInv W a.secParam Q pkCap st) {res : List Bool × WordForgerState}
    (hres : res ∈ OracleComp.support (wordPhaseAHandler W recordTagOnNone a ((), raw) st)) :
    phaseAInv W a.secParam Q pkCap res.2 ∧
    (encWordForgerState res.2).length ≤
      (encWordForgerState st).length + phaseAStepBound W a.secParam Q pkCap simCap := by
  cases hst : st.anchors[i]? with
  | none =>
    supp_cases hres [wordPhaseAHandler, hd, hst, OracleComp.support]
    exact ⟨hInv, Nat.le_add_right _ _⟩
  | some entry =>
    rcases entry with ⟨pkI, sk?⟩
    cases sk? with
    | none =>
      supp_cases hres [wordPhaseAHandler, hd, hst, OracleComp.support,
        ProbOracleComp.supportWith_query]
      rename_i w hw
      cases hp : (UOV.HashAndSign.parseSaltedSigWord (W.saltLen a.secParam)
          (w.take (W.sigCap a.secParam))).2 <;>
      · simp only [hp] at hw
        supp_cases hw [OracleComp.support, ProbOracleComp.supportWith_query]
        all_goals exact ⟨hInv, by
          enc_len [phaseAStepBound, encWordForgerState_apply, normalizeBits_length,
            UOV.HashAndSign.parseSaltedSigWord_length, W.sys.eval_length]⟩
    | some sk =>
      supp_cases hres [wordPhaseAHandler, hd, hst, OracleComp.support,
        ProbOracleComp.support_sample (spec := fun _ : Bool × List Bool => List Bool),
        ProbOracleComp.supportWith_query, BitString.eval_sampleList,
        BitString.mem_support_uniformList_iff]
      exact ⟨hInv, by enc_len [phaseAStepBound, encWordForgerState_apply, normalizeBits_length]⟩

/-- Per-step state-invariant and additive encoded-length growth bound for `wordPhaseAHandler`. -/
private lemma wordPhaseAHandler_step_growth (W : WordVoleIhatBundle) (recordTagOnNone : Bool)
    {kC kD cH dH cP dP cV dV : ℕ}
    (hkeyLen : ∀ n kp, kp ∈ (ProbComp.eval (W.sys.keyGen n)).support →
      (encProd encBits encBits kp).length ≤ kC * ((encUnary n).length + 1) ^ kD)
    (hH : ∀ n hq s res, res ∈ (ProbComp.eval (W.simH n hq s)).support →
      res.2.length ≤ s.length + cH * (n + hq.length + 1) ^ dH)
    (hP : ∀ n x s res, res ∈ (ProbComp.eval (W.simP n x s)).support →
      res.2.length ≤ s.length + cP * (n + (encWordRedeemInst x).length + 1) ^ dP ∧
      (encSilentOption encBits res.1).length ≤ cP * (n + (encWordRedeemInst x).length + 1) ^ dP)
    (hV : ∀ inp : WordVerifySimIn, ∀ res ∈ (ProbComp.eval (wordVerifySimH W inp)).support,
      res.2.length ≤ inp.simState.length +
        cV * ((encWordVerifyIn ⟨inp.secParam, inp.inst, inp.pf⟩).length + 1) ^ dV)
    (a : PhaseACaller) (Q : ℕ) (raw : List Bool)
    (hraw : (encWordRomDef2QuerySum (wordRomDef2QueryDecoder.decode raw)).length ≤ Q)
    (st : WordForgerState) :
    let pkCap := a.pkStar.length + kC * (a.secParam + 1) ^ kD
    let simCap := phaseASimCap W cH dH cP dP cV dV a.secParam Q pkCap
    phaseAInv W a.secParam Q pkCap st →
    ∀ {res : List Bool × WordForgerState},
      res ∈ OracleComp.support (wordPhaseAHandler W recordTagOnNone a ((), raw) st) →
      phaseAInv W a.secParam Q pkCap res.2 ∧
      (encWordForgerState res.2).length ≤
        (encWordForgerState st).length + phaseAStepBound W a.secParam Q pkCap simCap := by
  intro pkCap simCap hInv res hres
  rcases hInv with ⟨hAnch, hHon, hNfC⟩
  rcases hd : wordRomDef2QueryDecoder.decode raw with
    hq | (k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩) | ⟨⟩ | ⟨i, ctxIss, c⟩ | ⟨i, ctxIss⟩ | reqR
  all_goals
    rw [hd] at hraw
    simp only [encWordRomDef2QuerySum, encSum_inl, encSum_inr, length_encProd, encBits_apply,
      List.length_cons] at hraw
  · supp_cases hres [wordPhaseAHandler, hd, OracleComp.support,
      ProbOracleComp.support_sample (spec := fun _ : Bool × List Bool => List Bool)]
    have hs' := (hH a.secParam hq st.simState _ ‹_›).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left cH
        (Nat.pow_le_pow_left (show a.secParam + hq.length + 1 ≤ a.secParam + Q + 1 by omega) dH)) _)
    exact ⟨⟨hAnch, hHon, hNfC⟩,
      by enc_len [simCap, phaseASimCap, phaseAStepBound, encWordForgerState_apply]⟩
  · supp_cases hres [wordPhaseAHandler, hd, OracleComp.support,
      ProbOracleComp.support_sample (spec := fun _ : Bool × List Bool => List Bool)]
    have hcc := wordLazyLookupOrSample_len_le encBits (W.comLen a.secParam) k st.comCache ‹_›
    simp only [encBits_apply] at hcc
    exact ⟨⟨hAnch, hHon, hNfC⟩, by enc_len [phaseAStepBound, encWordForgerState_apply]⟩
  · supp_cases hres [wordPhaseAHandler, hd, OracleComp.support, ProbOracleComp.supportWith_query]
    exact ⟨⟨hAnch, hHon, hNfC⟩,
      by enc_len [phaseAStepBound, encWordForgerState_apply, normalizeBits_length]⟩
  · supp_cases hres [wordPhaseAHandler, hd, OracleComp.support,
      ProbOracleComp.support_sample (spec := fun _ : Bool × List Bool => List Bool)]
    · have hdc := wordLazyLookupOrSample_len_le (encProd encBits (encProd encBits encNat))
        (W.nfLen a.secParam) (k, ctx, ctr) st.deriveCache ‹_›
      simp only [length_encProd, encBits_apply] at hdc
      exact ⟨⟨hAnch, hHon, hNfC⟩, by enc_len [phaseAStepBound, encWordForgerState_apply]⟩
    · exact ⟨⟨hAnch, hHon, hNfC⟩, Nat.le_add_right _ _⟩
  · have hPush : ∀ (pk : List Bool) (sk? : Option (List Bool)), pk.length ≤ pkCap →
        ∀ e ∈ st.anchors ++ [(pk, sk?)], e.1.length ≤ pkCap := fun pk sk? hpk e he =>
      (List.mem_append.mp he).elim (hAnch e) fun h => (List.mem_singleton.mp h) ▸ hpk
    supp_cases hres [wordPhaseAHandler, hd, OracleComp.support,
      ProbOracleComp.support_sample (spec := fun _ : Bool × List Bool => List Bool)]
    · exact ⟨⟨hPush a.pkStar none (Nat.le_add_right _ _), hHon, hNfC⟩,
        by enc_len [pkCap, phaseAStepBound, encWordForgerState_apply, encList_append]⟩
    · rename_i kp hkp
      have hkpLen : 2 * kp.1.length + 1 + kp.2.length ≤ kC * (a.secParam + 1) ^ kD := by
        simpa [length_encProd, encBits_apply, encUnary_apply] using hkeyLen a.secParam kp hkp
      exact ⟨⟨hPush kp.1 (some kp.2) (by
          dsimp only [pkCap]
          omega), hHon, hNfC⟩,
        by enc_len [pkCap, phaseAStepBound, encWordForgerState_apply, encList_append]⟩
  · exact wordPhaseA_issue_growth W recordTagOnNone a Q pkCap simCap raw i ctxIss c hd
      (by omega) st ⟨hAnch, hHon, hNfC⟩ hres
  · cases hst : st.anchors[i]? with
    | none =>
      supp_cases hres [wordPhaseAHandler, hd, hst, OracleComp.support]
      exact ⟨⟨hAnch, hHon, hNfC⟩, Nat.le_add_right _ _⟩
    | some entry =>
      supp_cases hres [wordPhaseAHandler, hd, hst, OracleComp.support]
      have hpk := hAnch entry (List.mem_of_getElem? hst)
      exact ⟨⟨hAnch, fun e he => (List.mem_append.mp he).elim (hHon e)
        (fun h => (List.mem_singleton.mp h) ▸ show ctxIss.length ≤ Q by omega), hNfC⟩,
        by enc_len [phaseAStepBound, encWordForgerState_apply, encList_append]⟩
  · cases hst : st.honMeta[reqR.honIdx]? with
    | none =>
      supp_cases hres [wordPhaseAHandler, hd, hst, OracleComp.support]
      exact ⟨⟨hAnch, hHon, hNfC⟩, Nat.le_add_right _ _⟩
    | some hm =>
      have hTail := wordPhaseA_redeemTail_growth W (kC := kC) (kD := kD) (cH := cH) (dH := dH)
        hP hV a Q st reqR hm.2 (by omega) (hHon hm (List.mem_of_getElem? hst))
      simp only [wordPhaseAHandler, hd, hst] at hres
      split_ifs at hres with hval hqH hctr
      · rw [OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hres
        obtain ⟨r, hr, htail⟩ := hres
        rw [← OracleComp.support,
          ProbOracleComp.support_sample (spec := fun _ : Bool × List Bool => List Bool)] at hr
        have hqL : (encProd encNat (encProd encBits encNat)
            (reqR.honIdx, reqR.ctxRed, reqR.ctr)).length ≤ Q := by
          simp only [encWordRedeemReq_apply, length_encProd, encBits_apply] at hraw ⊢
          omega
        have ⟨hnf, hnc, hncL⟩ := wordLazyLookupOrSample_growth
          (encProd encNat (encProd encBits encNat)) (W.nfLen a.secParam) _ st.nfHonCache hNfC hr
        exact hTail r.1 r.2 hAnch hHon hnf hnc (by omega) res htail
      · exact hTail _ st.nfHonCache hAnch hHon List.length_replicate hNfC
          (Nat.le_add_right _ _) res hres
      · exact hTail _ st.nfHonCache hAnch hHon List.length_replicate hNfC
          (Nat.le_add_right _ _) res hres
      · supp_cases hres [OracleComp.support]
        exact ⟨⟨hAnch, hHon, hNfC⟩, Nat.le_add_right _ _⟩

/-- Word-level realizing program for Phase A (`A.prog n` interpreted through `wordPhaseAHandler`),
taking `(n, pkStar, aStar)`. -/
noncomputable def wordPhaseAProg (W : WordVoleIhatBundle) (A : WordRomDef2Adversary)
    (recordTagOnNone : Bool) :
    ℕ × List Bool × ℕ → FunctionOracleComp Bool (List WordDef2Tuple × WordForgerState)
  | (n, pkStar, aStar) =>
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (wordPhaseAHandler W recordTagOnNone ⟨n, pkStar, aStar⟩))
      (A.prog n)).run ⟨W.simInit n, [], [], [], [], [], [], []⟩

/-- Uniform strict oracle-PPT certificate for running Phase A (`wordPhaseAProg`). -/
theorem isOraclePPTOn_wordPhaseA (W : WordVoleIhatBundle) (A : WordRomDef2Adversary)
    (recordTagOnNone : Bool) :
    IsOraclePPTOn (encProd encUnary (encProd encBits encUnary))
      (encProd (encList encWordDef2Tuple) encWordForgerState)
      (wordPhaseAProg W A recordTagOnNone) := by
  obtain ⟨qC, qD, hqb⟩ := A.prog_ppt.query_bounds
  obtain ⟨decC, decD, hdec⟩ :=
    wordRomDef2QueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨kC, kD, hkeyLen⟩ := W.sys.keyGen_ppt.length_le
  obtain ⟨cH, dH, hH⟩ := W.simH_growth
  obtain ⟨cP, dP, hP⟩ := W.simP_growth
  obtain ⟨cV, dV, hV⟩ := wordVerifySimH_growth W
  have _ := W.simInit_poly
  let Qraw (a : PhaseACaller) : ℕ := qC * ((encUnary a.secParam).length + 1) ^ qD
  let Q (a : PhaseACaller) : ℕ := decC * (Qraw a + 1) ^ decD
  let pkCap (a : PhaseACaller) : ℕ := a.pkStar.length + kC * (a.secParam + 1) ^ kD
  let G (a : PhaseACaller) : ℕ := phaseAStepBound W a.secParam (Q a) (pkCap a)
    (phaseASimCap W cH dH cP dP cV dV a.secParam (Q a) (pkCap a))
  have hCaller : IsOraclePPTOn encPhaseACaller
      (encProd (encList encWordDef2Tuple) encWordForgerState)
      (fun caller =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (wordPhaseAHandler W recordTagOnNone caller))
          (A.prog caller.secParam)).run
            ⟨W.simInit caller.secParam, [], [], [], [], [], [], []⟩) :=
    A.prog_ppt.run_interpret_preprocess_open_of_budget
      (input := encPhaseACaller) (operationEncoding := encUnit)
      (stateEncoding := encWordForgerState) (handler := wordPhaseAHandler W recordTagOnNone)
      (prepare := PhaseACaller.secParam)
      (initial := fun a => ⟨W.simInit a.secParam, [], [], [], [], [], [], []⟩)
      (budget := Qraw) (growth := G) (by fun_prop)
      (isOraclePPTOn_wordPhaseAHandler W recordTagOnNone) (by fun_prop) (by
        dsimp only [Qraw]
        polytime)
      (fun a => (hqb a.secParam).1) (fun a => (hqb a.secParam).2)
      (fun a _ => phaseAInv W a.secParam (Q a) (pkCap a))
      (fun _ => ⟨by simp, by simp, by simp⟩) (by
        have hSecP : ComputableInPolyTime PhaseACaller.secParam encPhaseACaller encUnary := by
          fun_prop
        have hSec : PolyBounded (fun a : PhaseACaller => (encPhaseACaller a).length)
            (fun a => a.secParam) :=
          PolyBounded.self.mono fun a => by
            simpa [encUnary_apply] using encPhaseACaller_secParam_length_le a
        have hPk : PolyBounded (fun a : PhaseACaller => (encPhaseACaller a).length)
            (fun a => a.pkStar.length) :=
          PolyBounded.self.mono fun a => by
            simpa [encBits_apply] using encPhaseACaller_pkStar_length_le a
        have hCom := (W.comLen_poly.comp hSecP).polyBounded_length
        have hSalt := (W.saltLen_poly.comp hSecP).polyBounded_length
        have hNf := (W.nfLen_poly.comp hSecP).polyBounded_length
        have hTgt := (W.sys.targetLen_poly.comp hSecP).polyBounded_length
        dsimp only [G, phaseAStepBound, phaseASimCap, pkCap, Q, Qraw]
        growth_poly)
      fun a _ ⟨_, raw⟩ st _ hraw hInv res hres =>
        wordPhaseAHandler_step_growth W recordTagOnNone hkeyLen hH hP hV a (Q a) raw
          ((hdec raw).trans (Nat.mul_le_mul_left decC
            (Nat.pow_le_pow_left
              (by simpa [encBits_apply] using Nat.add_le_add_right hraw 1) decD)))
          st hInv hres
  have _ := hCaller
  unfold wordPhaseAProg
  realize_ppt

/-! ### Shared Stateful-Simulation Coupling and Phase-A Exact `PMF` Coupling -/

/-- Generic stateful-simulation coupling shared by Phase A (`phaseA_runWith_bind_eq`) and Phase 2
(`WordReduction.extCall_runWith_eq` / `candExtCall_runWith_eq`). -/
lemma runWith_simulate_simulateState_map_eq
    {Q₂ Q₃ S₁ S₂ EState α : Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type}
    (toQ₂ : Unit × List Bool → ProbOracleComp R₂ (List Bool))
    (hTyped : (q : Q₂) → StateT S₁ (ProbOracleComp R₃) (R₂ q))
    (toWord : (q : Q₃) → FunctionOracleComp Bool (R₃ q))
    (wHandler : Unit × List Bool → S₂ → FunctionOracleComp Bool (List Bool × S₂))
    (encS : S₁ → S₂)
    (oracle : Bool × List Bool → EState → PMF (List Bool × EState))
    (hStep : ∀ q s e',
      (ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate toWord
          ((ProbOracleComp.simulateState hTyped (toQ₂ q)).run s)) e').map
        (fun ((r, s'), e'') => (r, (encS s', e''))) =
      (ProbOracleComp.runWith oracle (wHandler q (encS s)) e').map
        (fun ((r, ws'), e'') => (r, (ws', e''))))
    (prog : FunctionOracleComp Unit α) (s₀ : S₁) (e : EState) :
    (ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate toWord
        ((ProbOracleComp.simulateState hTyped (ProbOracleComp.simulate toQ₂ prog)).run s₀)) e).map
      (fun ((r, s'), e') => (r, encS s', e')) =
    (ProbOracleComp.runWith oracle
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) wHandler)
        prog).run (encS s₀)) e).map
      (fun ((r, ws'), e') => (r, ws', e')) := by
  let hL : Unit × List Bool → (S₁ × EState) → PMF (List Bool × (S₁ × EState)) := fun q ⟨s, e'⟩ =>
    (ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate toWord ((ProbOracleComp.simulateState hTyped (toQ₂ q)).run s))
      e').map fun ((r, s'), e'') => (r, (s', e''))
  let hR : Unit × List Bool → (S₂ × EState) → PMF (List Bool × (S₂ × EState)) := fun q ⟨ws, e'⟩ =>
    (ProbOracleComp.runWith oracle (wHandler q ws) e').map fun ((r, ws'), e'') => (r, (ws', e''))
  have hMap := ProbOracleComp.runWith_map_state hL hR (fun (s, e') => (encS s, e'))
    (fun q ⟨s, e'⟩ => by
      dsimp only [hL, hR]
      rw [PMF.map_comp]
      exact hStep q s e') prog (s₀, e)
  have hLHS : ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate toWord
        ((ProbOracleComp.simulateState hTyped (ProbOracleComp.simulate toQ₂ prog)).run s₀)) e =
      (ProbOracleComp.runWith hL prog (s₀, e)).map fun (r, (s', e')) => ((r, s'), e') := by
    rw [ProbOracleComp.simulateState_simulate, ProbOracleComp.simulate_simulateState,
      ProbOracleComp.runWith_simulateState]
    rfl
  have hRHS : ProbOracleComp.runWith oracle
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) wHandler)
        prog).run (encS s₀)) e =
      (ProbOracleComp.runWith hR prog (encS s₀, e)).map fun (r, (ws', e')) => ((r, ws'), e') :=
    ProbOracleComp.runWith_simulateState (handler := wHandler) prog (encS s₀) oracle e
  rw [hLHS, hRHS, PMF.map_comp, PMF.map_comp, ← hMap, PMF.map_comp]
  rfl

/-- Issue-query step of the Phase-A exact `PMF` coupling (`phaseA_step_coupling`). -/
private lemma phaseA_issue_step_coupling (W : WordVoleIhatBundle) (recordTagOnNone : Bool) (n : ℕ)
    (pkStar : List Bool) (aStar : ℕ)
    {EState : Type} (oracle : Bool × List Bool → EState → PMF (List Bool × EState))
    (raw : List Bool) (i : ℕ) (ctxIss c : List Bool)
    (hDec : wordRomDef2QueryDecoder.decode raw = .inr (.inr (.inr (.inl (i, ctxIss, c)))))
    (st : WForgerSt W n) (e : EState) :
    let hTyped := def2SaltedForgerStep (W.toParams n) (W.maxCtr n) (W.qHon n) (W.toSim n)
      (W.toVithVerify n) pkStar aStar recordTagOnNone
    (ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate (saltedForgerToWordQuery W n)
        ((ProbOracleComp.simulateState hTyped (wordDef2QueryToTyped W n ((), raw))).run st)) e).map
      (fun ((r, st'), e') => (r, (encodeForgerState W n st', e'))) =
    (ProbOracleComp.runWith oracle
      (wordPhaseAHandler W recordTagOnNone ⟨n, pkStar, aStar⟩ ((), raw) (encodeForgerState W n st))
      e).map (fun ((r, ws'), e') => (r, (ws', e'))) := by
  intro hTyped
  dsimp only [wordDef2QueryToTyped, wordPhaseAHandler]
  rw [hDec]
  dsimp only
  rw [ProbOracleComp.simulateState_map, StateT.run_map, ProbOracleComp.simulateState_query]
  simp only [hTyped, def2SaltedForgerStep, StateT.run, encodeForgerState]
  cases hst : st.anchors[i]? with
  | none => simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
  | some entry =>
    rcases entry with ⟨pkI, sk?⟩
    cases sk? with
    | none =>
      simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, saltedForgerToWordQuery, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        encBitString_ofList_eq_normalizeBits, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨w, e₁⟩ _ => ?_
      dsimp only [UOV.HashAndSign.decodeSaltedSig]
      have hCom : List.ofFn (BitString.ofList (W.comLen n) c) = normalizeBits (W.comLen n) c := by
        simpa only [encBitString_apply] using encBitString_ofList_eq_normalizeBits (W.comLen n) c
      have hSalt := BitString.ofFn_ofList
        (UOV.HashAndSign.parseSaltedSigWord_length (W.saltLen n) (w.take (W.sigCap n)))
      cases hp : (UOV.HashAndSign.parseSaltedSigWord (W.saltLen n) (w.take (W.sigCap n))).2 with
      | some s =>
        have hEval := BitString.ofFn_ofList (W.sys.eval_length n pkI s)
        simp [hp, WordVoleIhatBundle.toParams,
          UOV.HashAndSign.WordTrapdoorPreimageSystem.toTyped, encBitString_apply, hCom, hSalt,
          hEval, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
      | none =>
        split_ifs with hrec
        · simp only [hp, encBitString_apply, hCom, hSalt, saltedForgerToWordQuery,
            ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
            ProbOracleComp.simulate_pure, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, Prod.map_fst, Prod.map_snd,
            id_eq, Prod.map_apply, Option.map_none, encOption_none, List.map_cons, pmf_norm,
            Function.comp_def]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨tw, e₂⟩ _ => ?_
          have hT : List.ofFn
              (BitString.ofList (W.sys.targetLen n) (tw.take (W.sys.targetLen n))) =
              normalizeBits (W.sys.targetLen n) (tw.take (W.sys.targetLen n)) := by
            simpa only [encBitString_apply] using
              encBitString_ofList_eq_normalizeBits (W.sys.targetLen n)
                (tw.take (W.sys.targetLen n))
          simp [hT]
        · simp [hp, encBitString_apply, hCom, ProbOracleComp.simulate_pure,
            ProbOracleComp.runWith_pure]
    | some sk =>
      simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        saltedForgerToWordQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        ProbComp.eval_uniform, eval_bitString_sampleList_eq_map, Prod.map_apply, id_eq,
        encBitString_ofList_eq_normalizeBits, WordVoleIhatBundle.toParams,
        UOV.HashAndSign.WordTrapdoorPreimageSystem.toTyped, pmf_norm, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun salt _ =>
        PMF.bind_congr_on_support _ _ _ fun ⟨tw, e₁⟩ _ => ?_
      simp only [Prod.map_apply, id_eq, List.map_cons, Option.map_map,
        encBitString_ofList_eq_normalizeBits, Function.comp_def]

private lemma phaseA_step_coupling (W : WordVoleIhatBundle) (recordTagOnNone : Bool) (n : ℕ)
    (pkStar : List Bool) (aStar : ℕ)
    {EState : Type} (oracle : Bool × List Bool → EState → PMF (List Bool × EState))
    (q : Unit × List Bool) (st : WForgerSt W n) (e : EState) :
    let hTyped := def2SaltedForgerStep (W.toParams n) (W.maxCtr n) (W.qHon n) (W.toSim n)
      (W.toVithVerify n) pkStar aStar recordTagOnNone
    let typedRun := ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate (saltedForgerToWordQuery W n)
        ((ProbOracleComp.simulateState hTyped (wordDef2QueryToTyped W n q)).run st)) e
    typedRun.map (fun ((r, st'), e') => (r, (encodeForgerState W n st', e'))) =
      (ProbOracleComp.runWith oracle
        (wordPhaseAHandler W recordTagOnNone ⟨n, pkStar, aStar⟩ q (encodeForgerState W n st))
        e).map (fun ((r, ws'), e') => (r, (ws', e'))) := by
  rcases q with ⟨_, raw⟩
  rcases hDec : wordRomDef2QueryDecoder.decode raw with
    hq | (k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩) | ⟨⟩ | ⟨i, ctxIss, c⟩ | ⟨i, ctxIss⟩ | reqR
  case inr.inr.inr.inl =>
    exact phaseA_issue_step_coupling W recordTagOnNone n pkStar aStar oracle raw i ctxIss c hDec
      st e
  all_goals
    dsimp only [wordDef2QueryToTyped, wordPhaseAHandler]
    rw [hDec]
    dsimp only
  · simp only [ProbOracleComp.simulateState_query, def2SaltedForgerStep, StateT.run,
      WordVoleIhatBundle.toSim, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.simulate_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, pmf_norm, Function.comp_def]
    rfl
  · rw [ProbOracleComp.simulateState_map, StateT.run_map, ProbOracleComp.simulateState_query]
    simp only [def2SaltedForgerStep, StateT.run, encodeForgerState, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm,
      bind_eval_wordLazyLookupOrSample]
  · rw [ProbOracleComp.simulateState_map, StateT.run_map, ProbOracleComp.simulateState_query]
    simp only [def2SaltedForgerStep, StateT.run, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
      saltedForgerToWordQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, Prod.map_apply, id_eq,
      encBitString_ofList_eq_normalizeBits, encodeForgerState, pmf_norm, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨w, e₁⟩ _ => ?_
    simp only [Prod.map_apply, id_eq, List.map_cons, encBitString_ofList_eq_normalizeBits]
  · rw [ProbOracleComp.simulateState_map, StateT.run_map, ProbOracleComp.simulateState_query]
    simp only [def2SaltedForgerStep, StateT.run]
    split_ifs with hctr
    · simp only [encodeForgerState, ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
        Prod.map_apply, id_eq, pmf_norm, bind_eval_wordLazyLookupOrSample]
    · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
  · simp only [ProbOracleComp.simulateState_query, def2SaltedForgerStep, StateT.run,
      encodeForgerState]
    split_ifs with hlen
    · simp [hlen, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
    · simp [hlen, WordVoleIhatBundle.toParams, UOV.HashAndSign.WordTrapdoorPreimageSystem.toTyped,
        ProbOracleComp.simulate_sample, ProbOracleComp.runWith_sample, pmf_norm, Function.comp_def]
  · rw [ProbOracleComp.simulateState_map, StateT.run_map, ProbOracleComp.simulateState_query]
    simp only [def2SaltedForgerStep, StateT.run, encodeForgerState]
    cases st.anchors[i]? <;>
      simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
  · rw [ProbOracleComp.simulateState_map, StateT.run_map, ProbOracleComp.simulateState_query]
    simp only [def2SaltedForgerStep, StateT.run, encodeForgerState]
    cases st.honMeta[reqR.honIdx]? with
    | none => simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
    | some hm =>
      rcases hm with ⟨pkI, ctxIss⟩
      dsimp only [WordVoleIhatBundle.toParams, voleValidBound]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      split_ifs with hval hqH hctr
      · simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map, Function.comp_def,
          bind_eval_wordLazyLookupOrSample]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨nf, nc⟩ _ =>
          PMF.bind_congr_on_support _ _ _ fun ⟨pf?, s₁⟩ _ => ?_
        cases pf? with
        | none => simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
        | some pf =>
          simp only [runVerifySimH_toSim_eq_wordVerifySimH, WordRedeemInst.ofTyped,
            ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
            ProbOracleComp.simulate_pure, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, Prod.map, id_eq,
            pmf_norm, Function.comp_def]
          rfl
      rotate_left 2
      · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
      all_goals
        simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_bind,
          Function.comp_def]
        rw [show ((W.toSim n).simP ⟨reqR.policy, default, ctxIss, reqR.ctxRed, reqR.chal,
              reqR.bound⟩ st.simState).eval =
            (W.simP n ⟨reqR.policy, List.replicate (W.nfLen n) false, ctxIss, reqR.ctxRed,
              reqR.chal, reqR.bound⟩ st.simState).eval by
            simp only [WordVoleIhatBundle.toSim, WordRedeemInst.ofTyped, encBitString_default]]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨pf?, s₁⟩ _ => ?_
        cases pf? with
        | none => simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
        | some pf =>
          simp only [runVerifySimH_toSim_eq_wordVerifySimH, WordRedeemInst.ofTyped,
            Option.map_some, encBitString_default, ProbOracleComp.simulate_bind,
            ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, Prod.map, id_eq, pmf_norm, Function.comp_def]

lemma phaseA_runWith_bind_eq (W : WordVoleIhatBundle) (A : WordRomDef2Adversary)
    (recordTagOnNone : Bool) (n : ℕ) (pkStar : List Bool) (aStar : ℕ)
    {EState β : Type} (oracle : Bool × List Bool → EState → PMF (List Bool × EState)) (e : EState)
    (fTyped : List (WTuple W n) → WForgerSt W n → EState → PMF β)
    (fWord : List WordDef2Tuple → WordForgerState → EState → PMF β)
    (hf : ∀ wOuts st e₁,
      fTyped (wOuts.map (toTypedTuple W n)) st e₁ = fWord wOuts (encodeForgerState W n st) e₁) :
    let hTyped := def2SaltedForgerStep (W.toParams n) (W.maxCtr n) (W.qHon n) (W.toSim n)
      (W.toVithVerify n) pkStar aStar recordTagOnNone
    let initT : WForgerSt W n := ⟨W.simInit n, [], [], [], [], [], [], []⟩
    (ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate (saltedForgerToWordQuery W n)
        ((ProbOracleComp.simulateState hTyped (A.toAdversary W n)).run initT)) e).bind
      (fun ((outs, st'), e₁) => fTyped outs st' e₁) =
    (ProbOracleComp.runWith oracle
      (wordPhaseAProg W A recordTagOnNone (n, pkStar, aStar)) e).bind
      (fun ((wOuts, ws'), e₁) => fWord wOuts ws' e₁) := by
  intro hTyped initT
  have hMap := runWith_simulate_simulateState_map_eq (wordDef2QueryToTyped W n) hTyped
    (saltedForgerToWordQuery W n) (wordPhaseAHandler W recordTagOnNone ⟨n, pkStar, aStar⟩)
    (encodeForgerState W n) oracle
    (fun q st e' => phaseA_step_coupling W recordTagOnNone n pkStar aStar oracle q st e')
    (A.prog n) initT e
  have hB := congrArg (PMF.bind · fun (wOuts, ws', e₁) => fWord wOuts ws' e₁) hMap
  simp only [PMF.bind_map, Function.comp_def] at hB
  dsimp only [WordRomDef2Adversary.toAdversary]
  rw [ProbOracleComp.simulateState_map, StateT.run_map, ProbOracleComp.simulate_map,
    ProbOracleComp.runWith_map, PMF.bind_map]
  exact (PMF.bind_congr_on_support _ _ _ fun ⟨⟨wOuts, st'⟩, e₁⟩ _ => hf wOuts st' e₁).trans hB

end Cslib.Crypto.AnonymousToken.VoleIHAT.Internal
