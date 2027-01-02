/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.AnonTag
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.LazyEngine
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Internal DDH-Planting Reduction for Salted TRS Anonymity

Internal proof scaffolding (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
implementing the trapdoor-free DDH distinguisher `anonDDHPreLoop` / `anonDDHOfSalt` and coupling it
to `anonTagPreLoop` under `lazyPlantOracle` + `bind_lazyPlant_eq_memoize` to prove
`anon_fresh_adv_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp

section AnonDDH

variable {Salt Issue M G State : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

/-- Challenge-index slot count `(qSign + 1) * (T + 1)` (strictly positive). -/
public abbrev anonTagSlots (qSign T : ℕ) : ℕ :=
  (qSign + 1) * (T + 1)

/-- Trapdoor-free lazy tag oracle: answers the `idxStar`-th distinct tag with `(Y, none)` and all
other distinct tags with fresh uniform `(r * g, some r)`. Never sees `y`. -/
@[expose] public noncomputable def ddhTagStep (g : G) (idxStar : ℕ) (Y : G)
    (tag : SaltedTRSTag Issue G n) (cs : List (SaltedTRSTag Issue G n × Option (ZMod q))) :
    PMF ((G × Option (ZMod q)) × List (SaltedTRSTag Issue G n × Option (ZMod q))) :=
  match cs.lookup tag with
  | some none => PMF.pure ((Y, none), cs)
  | some (some r) => PMF.pure ((r • g, some r), cs)
  | none =>
    if cs.length = idxStar then PMF.pure ((Y, none), (tag, none) :: cs)
    else (PMF.uniformOfFintype (ZMod q)).map fun r => ((r • g, some r), (tag, some r) :: cs)

/-- Stateful oracle handler answering adversary queries using `memoize` for `H_3` and `ddhTagStep`
for `H_1`. Never receives `x`, `y`, or `z`. -/
@[expose] public noncomputable def ddhOracleHandler (g : G) (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) (idxStar : ℕ) (Y : G) :
    SaltedTRSDomain Salt Issue M G n →
      StateT (List (SaltedTRSChalQuery Issue M G n × ZMod q) ×
        List (SaltedTRSTag Issue G n × Option (ZMod q))) PMF (SaltedTRSOut G q)
  | (a', .inl (.inl tag)) => fun (c3, cs) =>
    if a' = a then
      (ddhTagStep g idxStar Y tag cs).map fun (out, cs') => ((out.1, h1s tag), (c3, cs'))
    else PMF.pure (H₀ (a', .inl (.inl tag)), (c3, cs))
  | (a', .inr ch) => fun (c3, cs) =>
    if a' = a then
      (memoize (fun _ => PMF.uniformOfFintype (ZMod q)) ch c3).map fun (c, c3') =>
        ((f₁ ch, c), (c3', cs))
    else PMF.pure (H₀ (a', .inr ch), (c3, cs))
  | d => fun st => PMF.pure (H₀ d, st)

/-- Trapdoor-free post-challenge DDH loop (never receives `x`, `y`, `z`, or `Z`). -/
@[expose] public noncomputable def anonDDHPostLoop (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n)
    (idxStar : ℕ) (Y : G) (chal : Issue) :
    ℕ → Option (State × SaltedTRSSig G q n) →
      List (SaltedTRSChalQuery Issue M G n × ZMod q) ×
        List (SaltedTRSTag Issue G n × Option (ZMod q)) → PMF Bool
  | r, st, (c3, cs) =>
    (ProbOracleComp.runWith (ddhOracleHandler g a H₀ h1s f₁ idxStar Y)
      (B ⟨a, ring, st⟩) (c3, cs)).bind fun (act, (c3₁, cs₁)) =>
      match act with
      | .guess bit => PMF.pure bit
      | .challenge _ _ _ _ _ => PMF.pure false
      | .sign issue j m st' =>
        match r with
        | 0 => PMF.pure false
        | r' + 1 =>
          if issue = chal then PMF.pure false
          else
            (ddhTagStep g idxStar Y ⟨issue, ring⟩ cs₁).bind fun
              | ((_, none), _) => PMF.pure false
              | ((_, some rTag), cs₂) =>
                let a0 := trsMsgBase H₀ a ⟨issue, ring⟩ m
                let a1 := (trsPoint q j)⁻¹ • (rTag • ring j - a0)
                (simSigPMF g ⟨issue, ring⟩ m (rTag • g) a0 a1 c3₁).bind fun (sig, c3₂) =>
                  anonDDHPostLoop g a ring H₀ h1s f₁ B idxStar Y chal r' (some (st', sig))
                    (c3₂, cs₂)

/-- Trapdoor-free pre-challenge DDH loop receiving only `(ring, jStar, idxStar, Y, Z)` (never
`x`, `y`, or `z`). -/
@[expose] public noncomputable def anonDDHPreLoop (g : G) (side : Bool) (a : Salt)
    (ring : Fin n → G) (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n)
    (jStar : Fin n) (idxStar : ℕ) (Y Z : G) :
    ℕ → List Issue → Option (State × SaltedTRSSig G q n) →
      List (SaltedTRSChalQuery Issue M G n × ZMod q) ×
        List (SaltedTRSTag Issue G n × Option (ZMod q)) → PMF Bool
  | r, seen, st, (c3, cs) =>
    (ProbOracleComp.runWith (ddhOracleHandler g a H₀ h1s f₁ idxStar Y)
      (B ⟨a, ring, st⟩) (c3, cs)).bind fun (act, (c3₁, cs₁)) =>
      match act with
      | .guess _ => PMF.pure false
      | .challenge issue j₀ j₁ m st' =>
        if issue ∈ seen then PMF.pure false
        else if cond side j₁ j₀ = jStar then
          (ddhTagStep g idxStar Y ⟨issue, ring⟩ cs₁).bind fun
            | ((_, some _), _) => PMF.pure false
            | ((_, none), cs₂) =>
              let a0 := trsMsgBase H₀ a ⟨issue, ring⟩ m
              let a1 := (trsPoint q jStar)⁻¹ • (Z - a0)
              (simSigPMF g ⟨issue, ring⟩ m Y a0 a1 c3₁).bind fun (sig, c3₂) =>
                anonDDHPostLoop g a ring H₀ h1s f₁ B idxStar Y issue r (some (st', sig)) (c3₂, cs₂)
        else PMF.pure false
      | .sign issue j m st' =>
        match r with
        | 0 => PMF.pure false
        | r' + 1 =>
          (ddhTagStep g idxStar Y ⟨issue, ring⟩ cs₁).bind fun
            | ((_, none), _) => PMF.pure false
            | ((_, some rTag), cs₂) =>
              let a0 := trsMsgBase H₀ a ⟨issue, ring⟩ m
              let a1 := (trsPoint q j)⁻¹ • (rTag • ring j - a0)
              (simSigPMF g ⟨issue, ring⟩ m (rTag • g) a0 a1 c3₁).bind fun (sig, c3₂) =>
                anonDDHPreLoop g side a ring H₀ h1s f₁ B jStar idxStar Y Z r' (issue :: seen)
                  (some (st', sig)) (c3₂, cs₂)

/-- Per-sample DDH distinguisher PMF taking `(Y, Z)` with `pkStar = x * g` embedded at `jStar`. -/
@[expose] public noncomputable def anonDDHOfSalt [Fintype Salt] [Fintype Issue] [Fintype M]
    [Fintype G] [NeZero n] {P : ℕ} (g : G) (qSign T : ℕ) (real side : Bool)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (a : Salt) : PMF Bool :=
  (PMF.uniformOfFintype (Fin n)).bind fun jStar =>
    (PMF.uniformOfFintype (Fin (anonTagSlots qSign T))).bind fun idxStar =>
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).bind fun y =>
          (PMF.uniformOfFintype (ZMod q)).bind fun z =>
            (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rRing =>
              O.toPMF.bind fun H₀ =>
                (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
                  (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
                    let ring : Fin n → G := Function.update (fun j => rRing j • g) jStar (x • g)
                    let Z : G := if real then (x * y) • g else z • g
                    anonDDHPreLoop g side a ring H₀ h1s f₁ B jStar idxStar.val (y • g) Z qSign
                      [] none ([], [])

/-! ### Cache Invariant and Stepwise Coupling to `lazyPlantOracle` -/

/-- Replace each `Option (ZMod q)` slot in `cs` with `o.getD y`. -/
@[expose] public def plantMap (y : ZMod q) (cs : List (SaltedTRSTag Issue G n × Option (ZMod q))) :
    List (SaltedTRSTag Issue G n × ZMod q) :=
  cs.map fun p => (p.1, p.2.getD y)

/-- Cache invariant matching `ddhTagStep` entries to `tagIdx` slots. -/
@[expose] public def PlantInv (idx : ℕ) (cs : List (SaltedTRSTag Issue G n × Option (ZMod q)))
    (ts : List (SaltedTRSTag Issue G n)) : Prop :=
  cs.map Prod.fst = ts ∧ ts.Nodup ∧ ∀ t o, (t, o) ∈ cs → (o = none ↔ tagIdx t ts = idx)

omit [AddCommGroup G] [Module (ZMod q) G] [Fact q.Prime] in
private theorem plantMap_lookup (y : ZMod q) (t : SaltedTRSTag Issue G n) :
    ∀ cs : List (SaltedTRSTag Issue G n × Option (ZMod q)),
      (plantMap y cs).lookup t = (cs.lookup t).map fun o => o.getD y
  | [] => rfl
  | (k, o) :: rest => by
    simp only [plantMap, List.map_cons, List.lookup]
    cases h : (t == k) with
    | true => rfl
    | false => exact plantMap_lookup y t rest

private theorem lookup_mem_pair {K V : Type} [DecidableEq K] {t : K} {v : V}
    {cs : List (K × V)} (h : cs.lookup t = some v) : (t, v) ∈ cs := by
  obtain ⟨_, _, heq, _⟩ := List.lookup_eq_some_iff.mp h
  exact heq ▸ List.mem_append_right _ List.mem_cons_self

private theorem mem_map_fst_of_lookup {K V : Type} [DecidableEq K] {t : K} {v : V}
    {cs : List (K × V)} (h : cs.lookup t = some v) : t ∈ cs.map Prod.fst :=
  List.mem_map.mpr ⟨(t, v), lookup_mem_pair h, rfl⟩

omit [AddCommGroup G] [Module (ZMod q) G] [Fact q.Prime] in
private theorem plantInv_cons {idx : ℕ} {cs : List (SaltedTRSTag Issue G n × Option (ZMod q))}
    {ts : List (SaltedTRSTag Issue G n)} {t : SaltedTRSTag Issue G n} {o : Option (ZMod q)}
    (hinv : PlantInv idx cs ts) (ht : t ∉ ts) (ho : o = none ↔ cs.length = idx) :
    PlantInv idx ((t, o) :: cs) (t :: ts) := by
  obtain ⟨hm, hnd, hall⟩ := hinv
  refine ⟨by simp [hm], List.nodup_cons.mpr ⟨ht, hnd⟩, fun t' o' hmem => ?_⟩
  rcases List.mem_cons.mp hmem with h | hr
  · cases h
    have hlen : ts.length = cs.length := by rw [← hm, List.length_map]
    simpa [tagIdx, hlen] using ho
  · have ht' : t' ∈ ts := hm ▸ List.mem_map.mpr ⟨(t', o'), hr, rfl⟩
    have hne : t ≠ t' := fun he => ht (he ▸ ht')
    simpa [tagIdx, hne] using hall t' o' hr

/-- Couple one `ddhTagStep` to `lazyPlantOracle`. -/
public theorem couple_ddhTagStep {β : Type} (g : G) (idx : ℕ) (y : ZMod q)
    (tag : SaltedTRSTag Issue G n) (cs : List (SaltedTRSTag Issue G n × Option (ZMod q)))
    (ts : List (SaltedTRSTag Issue G n)) (hinv : PlantInv idx cs ts)
    (fL : (G × Option (ZMod q)) × List (SaltedTRSTag Issue G n × Option (ZMod q)) → PMF β)
    (fR : ZMod q × List (SaltedTRSTag Issue G n × ZMod q) → PMF β)
    (hagree : ∀ rTag o cs', PlantInv idx cs' (insertTag tag ts) →
      (o = none → rTag = y ∧ tagIdx tag (insertTag tag ts) = idx) →
      (∀ w, o = some w → rTag = w ∧ tagIdx tag (insertTag tag ts) ≠ idx) →
      fL ((rTag • g, o), cs') = fR (rTag, plantMap y cs')) :
    (ddhTagStep g idx (y • g) tag cs).bind fL =
      (lazyPlantOracle (PMF.uniformOfFintype (ZMod q)) y idx tag (plantMap y cs)).bind fR := by
  have ⟨hm, _, hall⟩ := hinv
  cases hl : cs.lookup tag with
  | some o =>
    have hmem : tag ∈ ts := hm ▸ mem_map_fst_of_lookup hl
    have hins : insertTag tag ts = ts := by simp [insertTag, hmem]
    have hiff := hall tag o (lookup_mem_pair hl)
    have hpl := plantMap_lookup y tag cs
    rw [hl] at hpl
    cases o with
    | none =>
      simp only [ddhTagStep, hl, lazyPlantOracle, hpl, Option.map_some, Option.getD_none,
        PMF.pure_bind]
      exact hagree y none cs (hins.symm ▸ hinv) (fun _ => ⟨rfl, hins.symm ▸ hiff.mp rfl⟩) (by simp)
    | some w =>
      simp only [ddhTagStep, hl, lazyPlantOracle, hpl, Option.map_some, Option.getD_some,
        PMF.pure_bind]
      exact hagree w (some w) cs (hins.symm ▸ hinv) (by simp) fun _ hw =>
        ⟨Option.some.inj hw, by rw [hins]; exact fun he => Option.some_ne_none w (hiff.mpr he)⟩
  | none =>
    have hnm : tag ∉ ts := fun hmt => by
      obtain ⟨⟨k, o⟩, hkm, rfl⟩ := List.mem_map.mp (hm.symm ▸ hmt)
      have := List.lookup_eq_none_iff.mp hl (k, o) hkm
      simp at this
    have hins : insertTag tag ts = tag :: ts := by simp [insertTag, hnm]
    have hpl := plantMap_lookup y tag cs
    rw [hl] at hpl
    have hlen : (plantMap y cs).length = cs.length := List.length_map _
    by_cases heq : cs.length = idx
    · simp only [ddhTagStep, hl, heq, ↓reduceIte, lazyPlantOracle, hpl, Option.map_none, hlen,
        PMF.pure_bind]
      have hi' := plantInv_cons hinv hnm (o := none) (by simp [heq])
      have hti : tagIdx tag (tag :: ts) = idx := by
        simp [tagIdx, ← hm, heq]
      exact hagree y none ((tag, none) :: cs) (hins.symm ▸ hi')
        (fun _ => ⟨rfl, hins.symm ▸ hti⟩) (by simp)
    · simp only [ddhTagStep, hl, heq, ↓reduceIte, lazyPlantOracle, hpl, Option.map_none, hlen,
        pmf_norm]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      have hi' := plantInv_cons hinv hnm (o := some r) (by simp [heq])
      have hti : tagIdx tag (tag :: ts) ≠ idx := by simp [tagIdx, ← hm, heq]
      exact hagree r (some r) ((tag, some r) :: cs) (hins.symm ▸ hi') (by simp) fun _ hw =>
        ⟨Option.some.inj hw, by rw [hins]; exact hti⟩

/-- Couple `ddhOracleHandler` to `simulateState anonTagRoute` under `lazyPlantOracle`. -/
public theorem couple_ddhRoute {α β : Type} (g : G) (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) (idx : ℕ) (y : ZMod q)
    (prog : SaltedTRSComp Salt Issue M G q n α) :
    ∀ c3 cs ts, PlantInv idx cs ts →
      ∀ (fL : α × (List (SaltedTRSChalQuery Issue M G n × ZMod q) ×
          List (SaltedTRSTag Issue G n × Option (ZMod q))) → PMF β)
        (fR : (α × (List (SaltedTRSChalQuery Issue M G n × ZMod q) ×
          List (SaltedTRSTag Issue G n))) × List (SaltedTRSTag Issue G n × ZMod q) → PMF β),
        (∀ x c3' cs' ts', PlantInv idx cs' ts' →
          (∀ t, t ∈ ts → t ∈ ts') → (∀ t, t ∈ ts → tagIdx t ts' = tagIdx t ts) →
          fL (x, (c3', cs')) = fR ((x, (c3', ts')), plantMap y cs')) →
        (ProbOracleComp.runWith (ddhOracleHandler g a H₀ h1s f₁ idx (y • g)) prog (c3, cs)).bind
            fL =
          (ProbOracleComp.runWith (lazyPlantOracle (PMF.uniformOfFintype (ZMod q)) y idx)
            ((ProbOracleComp.simulateState (anonTagRoute g a H₀ h1s f₁) prog).run (c3, ts))
            (plantMap y cs)).bind fR := by
  induction prog using OracleComp.induction with
  | pure x =>
    intro c3 cs ts hinv fL fR hag
    simp only [ProbOracleComp.simulateState_pure, StateT.run_pure, ProbOracleComp.runWith_pure,
      PMF.pure_bind]
    exact hag x c3 cs ts hinv (fun _ h => h) (fun _ _ => rfl)
  | query_bind r cont ih =>
    intro c3 cs ts hinv fL fR hag
    cases r with
    | inl m =>
      have h : PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := rfl
      rw [h]
      simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.simulateState_bind,
        ProbOracleComp.simulateState_sample, StateT.run_bind, StateT.run_lift, bind_assoc,
        pure_bind, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun i => ih i c3 cs ts hinv fL fR hag)
    | inr d =>
      have h : PFunctor.FreeM.bind (OracleComp.query (Sum.inr d)) cont =
          ProbOracleComp.query d >>= cont := rfl
      rw [h]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query, StateT.run_bind,
        PMF.bind_bind]
      rcases d with ⟨a', (tag | km) | ch⟩
      · by_cases ha : a' = a
        · simp only [ddhOracleHandler, anonTagRoute, StateT.run, ha, ↓reduceIte,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
            pmf_norm]
          refine couple_ddhTagStep g idx y tag cs ts hinv _ _ fun rTag _ cs' hi' _ _ => ?_
          exact ih _ c3 cs' (insertTag tag ts) hi' fL fR fun x c3'' cs'' ts'' hi'' hsub hti =>
            hag x c3'' cs'' ts'' hi'' (fun t ht => hsub t (mem_insertTag_of_mem ht))
              (fun t ht => (hti t (mem_insertTag_of_mem ht)).trans (tagIdx_insertTag_of_mem ht))
        · simp only [ddhOracleHandler, anonTagRoute, StateT.run, ha, ↓reduceIte,
            ProbOracleComp.runWith_pure, PMF.pure_bind]
          exact ih _ c3 cs ts hinv fL fR hag
      · simp only [ddhOracleHandler, anonTagRoute, StateT.run, ProbOracleComp.runWith_pure,
          PMF.pure_bind]
        exact ih _ c3 cs ts hinv fL fR hag
      · by_cases ha : a' = a
        · cases hl : c3.lookup ch with
          | some c =>
            simp only [ddhOracleHandler, anonTagRoute, StateT.run, ha, ↓reduceIte, hl,
              memoize_of_some _ _ _ _ hl, ProbOracleComp.runWith_pure, pmf_norm]
            exact ih _ c3 cs ts hinv fL fR hag
          | none =>
            simp only [ddhOracleHandler, anonTagRoute, StateT.run, ha, ↓reduceIte, hl,
              memoize_of_none _ _ _ hl, ProbOracleComp.runWith_sample_bind, ProbComp.eval_uniform,
              ProbOracleComp.runWith_pure, pmf_norm]
            exact congrArg (PMF.bind _) (funext fun c => ih _ ((ch, c) :: c3) cs ts hinv fL fR hag)
        · simp only [ddhOracleHandler, anonTagRoute, StateT.run, ha, ↓reduceIte,
            ProbOracleComp.runWith_pure, PMF.pure_bind]
          exact ih _ c3 cs ts hinv fL fR hag

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] in
/-- Running `anonTagSimSig` against any oracle leaves its state unchanged. -/
public theorem runWith_anonTagSimSig (g : G) (tag : SaltedTRSTag Issue G n) (m : M)
    (h a0 a1 : G) (c3 : List (SaltedTRSChalQuery Issue M G n × ZMod q))
    (oracle : SaltedTRSTag Issue G n → StateT (List (SaltedTRSTag Issue G n × ZMod q)) PMF (ZMod q))
    (mc : List (SaltedTRSTag Issue G n × ZMod q)) :
    ProbOracleComp.runWith oracle (anonTagSimSig g tag m h a0 a1 c3) mc =
      (simSigPMF g tag m h a0 a1 c3).map fun p => (p, mc) := by
  simp only [anonTagSimSig, simSigPMF, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbComp.eval_uniform, ProbOracleComp.runWith_pure, pmf_norm]
  exact PMF.bind_pure_comp _ _

/-- Couple `anonDDHPostLoop` to `anonTagPostLoop` once `chal` is planted at `idx`. -/
public theorem couple_postLoop (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n)
    (jStar : Fin n) (idx : ℕ) (y : ZMod q) (chal : Issue) :
    ∀ r st c3 cs ts, PlantInv idx cs ts →
      (⟨chal, ring⟩ : SaltedTRSTag Issue G n) ∈ ts → tagIdx ⟨chal, ring⟩ ts = idx →
      anonDDHPostLoop g a ring H₀ h1s f₁ B idx (y • g) chal r st (c3, cs) =
        (ProbOracleComp.runWith (lazyPlantOracle (PMF.uniformOfFintype (ZMod q)) y idx)
          (anonTagPostLoop g a ring H₀ h1s f₁ B chal jStar idx r st c3 ts) (plantMap y cs)).map
          (fun | ((b, opt), _) => b && decide (opt = some (jStar, idx)))
  | r, st, c3, cs, ts, hinv, hcmem, hctag => by
    rw [anonDDHPostLoop, anonTagPostLoop_eq]
    simp only [ProbOracleComp.runWith_bind, PMF.map_bind]
    refine couple_ddhRoute g a H₀ h1s f₁ idx y (B ⟨a, ring, st⟩) c3 cs ts hinv _ _
      fun act c3₁ cs₁ ts₁ hi₁ hsub₁ hti₁ => ?_
    cases act with
    | guess bit => simp
    | challenge => simp
    | sign issue j m st' =>
      cases r with
      | zero => simp
      | succ r' =>
        dsimp only; split_ifs with hch
        · simp
        · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
          refine couple_ddhTagStep g idx y ⟨issue, ring⟩ cs₁ ts₁ hi₁ _ _
            fun rTag o cs₂ hi₂ hnone hsome => ?_
          cases o with
          | none =>
            exfalso
            have h1 := (hnone rfl).2
            have h2 := (tagIdx_insertTag_of_mem (t := ⟨issue, ring⟩)
              (hsub₁ ⟨chal, ring⟩ hcmem)).trans ((hti₁ ⟨chal, ring⟩ hcmem).trans hctag)
            have heq := tagIdx_injective (insertTag_mem_self _ _)
              (mem_insertTag_of_mem (hsub₁ ⟨chal, ring⟩ hcmem)) (h1.trans h2.symm)
            exact hch (congrArg SaltedTRSTag.issue heq)
          | some w =>
            obtain ⟨rfl, _⟩ := hsome w rfl
            simp only [runWith_anonTagSimSig, PMF.bind_map, Function.comp_def]
            refine congrArg (PMF.bind _) (funext fun p => ?_)
            exact couple_postLoop g a ring H₀ h1s f₁ B jStar idx y chal r' (some (st', p.1)) p.2
              cs₂ _ hi₂ (mem_insertTag_of_mem (hsub₁ _ hcmem))
              ((tagIdx_insertTag_of_mem (hsub₁ _ hcmem)).trans ((hti₁ _ hcmem).trans hctag))


end AnonDDH

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
