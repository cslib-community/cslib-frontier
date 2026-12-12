/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowAccess
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorRow
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ProductVisit
public import CslibFrontier.Computability.StreamArithmetic.ScoreRank
public import CslibFrontier.Computability.StreamArithmetic.ScoreTerminalTour
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.StreamArithmetic.NumSchedule

/-!
# Digits of an incoming column gate

The incoming gate is a cutoff of the zero-padded rank of auxiliary scores in a
column. The task gate accepts counts of distinct sources at each rounded score.
It can thus use a predecessor count without requiring a bounded support list.
A listed predecessor can also supply its score at the shared cursor and restore
the target cursor using the returned port token.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
open Matrix.FourthRootHierarchyParams Turing.MultiTapeTM Finset NormalizedMoments
open Turing.MultiTapeTM.ComputableInSpace

/-- Column score digits indexed by predecessors, using zero at a missing position. -/
noncomputable def columnScoreDigits {V : Type} (pos : ℕ → Option V) (read : V → ℕ → Dig)
    (i t : ℕ) : Dig := (pos i).elim zeroDig fun x => read x t

private theorem columnScoreDigits_value {V : Type} {pos : ℕ → Option V} {read : V → ℕ → Dig}
    {score : V → ℝ} (hread : ∀ x, (streamVal fun t => (read x t).val) = score x) (i : ℕ) :
    (streamVal fun t => (columnScoreDigits pos read i t).val) = PosList.guarded pos score i := by
  cases h : pos i with
  | none => simp [columnScoreDigits, PosList.guarded, h, streamVal, zeroDig]
  | some x => simpa only [columnScoreDigits, PosList.guarded, h, Option.elim_some] using hread x

noncomputable section

local instance : Fintype Dig := Fintype.ofFinite Dig

/-- Run one column operand using the reusable visit procedure. A successful visit goes
to the source of the chosen predecessor and returns along its outgoing port. -/
theorem run_columnScoreDigits {V S : Type} {K : ℕ} (pos : ℕ → Option V)
    (read : V → ℕ → Dig) (cursor : S → V)
    (down : ℕ → S → Option (Fin K × S)) (score : ℕ → S → Dig × S)
    (up : Fin K → S → S) (i t : ℕ) (s : S)
    (hdown : (down i s).map (fun (_, z) => cursor z) = pos i)
    (hscore : ∀ z, score t z = (read (cursor z) t, z))
    (hup : ∀ {token z}, down i s = some (token, z) → up token z = s) :
    ((ProductVisit.proc K zeroDig).script ()).run
      (ProductVisit.oracle (fun _ => true) (down i) (fun _ => true) (score t) up) s =
        (columnScoreDigits pos read i t, s) := by
  have h : (pos i).filter (fun _ => true) = pos i := by cases pos i <;> rfl
  simpa only [columnScoreDigits, h, Function.comp_def] using
    ProductVisit.run_portRead zeroDig (pos i) cursor (down i) (fun _ => true)
      (fun z => read z t) (score t) up s hdown (fun {_ z} _ _ => hscore z) hup

end

/-- The gate applied to a rank in the unit interval. -/
def columnGateExpr : NumExpr Unit := .coSwitch (1 / 128) (1 / 64) 0 (.leaf ())

private theorem columnGateExpr_spec {a : Unit → ℝ} (ha : |a ()| ≤ 1) :
    columnGateExpr.Valid a ∧ columnGateExpr.eval a = concreteParams.incomingCutoff (a ()) := by
  have hv : (NumExpr.leaf ()).Valid a := ha
  refine ⟨NumExpr.valid_coSwitch hv (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [columnGateExpr, NumExpr.eval_coSwitch (by norm_num), incomingCutoff,
    concreteParams.τ₀_eq, concreteParams.τ₁_eq]
  norm_num [NumExpr.eval]

/-- The zero-padded rank of the column's score streams. -/
noncomputable def columnRankDigits {V : Type} (pos : ℕ → Option V) (read : V → ℕ → Dig)
    (k count t : ℕ) : Dig :=
  rankDigits k count (columnScoreDigits pos read) t

/-- The rank scan uses normalized column score streams. Each operand answer restores
its shared state, including the no-op between scans. -/
theorem run_columnRankDigits {V S : Type} {encQ : Option (ℕ × ℕ) ↪ List Bool}
    (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q) (encPair encNat encNat) encQ
      fun q => (encPair encNat encNat q).length)
    (pos : ℕ → Option V) (read : V → ℕ → Dig) (k count t : ℕ)
    (oracle : Option (ℕ × ℕ) → S → Dig × S) (s : S)
    (hread : ∀ i j, oracle (some (i, j)) s = (columnScoreDigits pos read i j, s))
    (hnoop : (oracle none s).2 = s) (hnorm : ∀ x, |streamVal fun j => (read x j).val| ≤ 1) :
    ((rankProc encDig hQ).script ⟨t, count, k⟩).run oracle s =
      (columnRankDigits pos read k count t, s) := by
  refine run_rankProc encDig hQ hread hnoop k t count ?_
  rw [abs_of_nonneg Finset.kthLargest_nonneg]
  refine Finset.kthLargest_le (by norm_num) fun i _ => ?_
  cases h : pos i with
  | none => simp [columnScoreDigits, h, streamVal, zeroDig]
  | some x => simpa [columnScoreDigits, h] using (abs_le.mp (hnorm x)).2

/-- The list may omit zero scores and include gaps, as long as it covers every nonzero
score and includes each listed source at most once. -/
theorem columnRankDigits_value {V : Type} {sources : Finset V} {score : V → ℝ}
    {pos : ℕ → Option V} (read : V → ℕ → Dig) {k count : ℕ} (hk : 0 < k)
    (hpos : PosList sources 0 (fun x => defaultEntry (score x)) count pos)
    (hscore : ∀ x, score x ∈ Set.Icc 0 1)
    (hread : ∀ x, (streamVal fun t => (read x t).val) = score x) :
    (streamVal fun t => (columnRankDigits pos read k count t).val) =
      Finset.kthLargest k sources score := by
  let values i := PosList.guarded pos score i
  have vals i : values i ∈ Set.Icc 0 1 := by
    cases h : pos i with
    | none => simp [values, PosList.guarded, h]
    | some x => simpa only [values, PosList.guarded, h, Option.elim_some] using hscore x
  have hnorm i : |streamVal (fun t => (columnScoreDigits pos read i t).val)| ≤ 1 := by
    rw [columnScoreDigits_value hread]
    change |values i| ≤ 1
    rw [abs_of_nonneg (vals i).1]
    exact (vals i).2
  have hstream := streamVal_rankDigits k count (columnScoreDigits pos read) (fun i _ => hnorm i)
  have heq : Finset.kthLargest k sources score =
      Finset.kthLargest k (Finset.range count) values := by
    have he := hpos.kthLargest_eq le_rfl hk (f := fun row => row 0)
      (by simp [defaultEntry])
    simp only [defaultEntry, ↓reduceIte, max_eq_right Finset.kthLargest_nonneg, values] at he ⊢
    exact he
  unfold columnRankDigits
  rw [hstream, heq]
  exact Finset.kthLargest_congr fun i _ => columnScoreDigits_value hread i

/-- Apply the incoming cutoff to a normalized column rank stream. -/
noncomputable def columnGateFromRankDigits (rank : ℕ → Dig) (t : ℕ) : Dig :=
  NumCtx.dig (fun _ => rank) ⟨.main columnGateExpr, t, 0⟩

/-- Compute one incoming gate digit with the numeric scheduler. The rank reader takes a
binary place and the shared state, and the scheduler preserves that state between reads. -/
theorem columnGateFromRankDigits_inSpace {α σ : Type} (encA : α ↪ List Bool)
    (encS : σ ↪ List Bool) (t : α → ℕ)
    (ht : ComputableInSpace t encA encUnary fun a => (encA a).length.log2)
    (rank : α → ℕ → σ → Dig)
    (hRank : ComputableInSpace (fun ((j, s), a) => rank a j s)
      (encPair (encPair encNat encS) encA) encDig
      fun x => (encPair encNat encS x.1).length + (encA x.2).length.log2)
    (start : α → σ) {S : α → ℕ} (hstart : ComputableInSpace start encA encS S) :
    ComputableInSpace (fun a =>
      columnGateFromRankDigits (fun j => rank a j (start a)) (t a))
      encA encDig fun a => S a + (encA a).length.log2 := by
  let leaf a (_ : Unit) j s := (rank a j s, s)
  let R := NumExpr.encLeafInput encUnit encS
  have hleaf : ComputableInSpace (fun (((i, j), s), a) => leaf a i j s)
      (encPair R encA) (encPair encDig encS)
      (fun x => (R x.1).length + (encA x.2).length.log2) := by
    have hr := budget_registers (encR := R) (encA := encA)
      (Bs := fun x => (R x.1).length + (encA x.2).length.log2) (.refl _)
    have hargs := budget_prod hr.fst'.snd' hr.snd'
    have hread := budget_let (S := fun a => (encA a).length.log2) hargs hRank (.refl _)
      (.of_le fun _ => Nat.le_add_left _ _)
    exact budget_prod hread hr.snd'
  have hrun := NumExpr.computableInSpace_run encA encUnit encS columnGateExpr t ht leaf hleaf
    start hstart (fun a s => s = start a) (fun _ => rfl)
    (fun a s hs => Nat.le_of_eq (congrArg (fun z => (encS z).length) hs))
    (fun _ _ _ _ hs => hs)
  let B (a : α) := S a + (encA a).length.log2
  have hS : S ≼ B := .of_le fun a => Nat.le_add_right _ _
  have hlog : (fun a => (encA a).length.log2) ≼ B := .of_le fun a => Nat.le_add_left _ _
  have hspace := (hS.add (hstart.length_le.trans hS)).add hlog
  refine (hrun.fst'.weaken hspace).of_enc_eq ?_
  intro a
  have h := NumCtx.run_eq_dig (read := leaf a) (s := start a)
    (fun _ j => rank a j (start a)) (fun _ _ => rfl) ⟨.main columnGateExpr, t a, 0⟩
  exact congrArg (fun z => encDig z.1) h.symm

private theorem columnGateFromRankDigits_value (rank : ℕ → Dig) {z : ℝ} (hz : |z| ≤ 1)
    (hval : (streamVal fun t => (rank t).val) = z) :
    (streamVal fun t => (columnGateFromRankDigits rank t).val) =
      concreteParams.incomingCutoff z := by
  have hnorm : |streamVal fun t => (rank t).val| ≤ 1 := hval.symm ▸ hz
  obtain ⟨hvalid, hcut⟩ := columnGateExpr_spec (a := fun _ =>
    streamVal fun t => (rank t).val) hnorm
  unfold columnGateFromRankDigits
  rw [NumExpr.streamVal_dig _ hvalid, hcut, hval]

/-- Incoming gate digits when a list enumerates the scored predecessors. -/
noncomputable def columnGateDigits {V : Type} (pos : ℕ → Option V) (read : V → ℕ → Dig)
    (k count t : ℕ) : Dig :=
  columnGateFromRankDigits (columnRankDigits pos read k count) t

/-- Applying the incoming cutoff to the column rank gives the gate for the listed sources. -/
theorem columnGateDigits_value {V : Type} {sources : Finset V} {score : V → ℝ}
    {pos : ℕ → Option V} (read : V → ℕ → Dig) {k count : ℕ} (hk : 0 < k)
    (hpos : PosList sources 0 (fun x => defaultEntry (score x)) count pos)
    (hscore : ∀ x, score x ∈ Set.Icc 0 1)
    (hread : ∀ x, (streamVal fun t => (read x t).val) = score x) :
    (streamVal fun t => (columnGateDigits pos read k count t).val) =
      concreteParams.incomingCutoff (Finset.kthLargest k sources score) := by
  refine columnGateFromRankDigits_value _ ?_ (columnRankDigits_value read hk hpos hscore hread)
  rw [abs_of_nonneg Finset.kthLargest_nonneg]
  exact Finset.kthLargest_le (by norm_num) fun x _ => (hscore x).2

/-- The auxiliary table can be read from clamped rows at the same scale used for the other
row functions. Its output ignores the second signal, so clamping that signal is harmless. -/
theorem taskAuxClamped_eq {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]
    {B : HierarchyBase HP} {E : ℕ → Estimates P HP} (p : EstimatorParams) (M b : ℕ)
    (τ : RowTask P HP) (hb : HP.θ + 64 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ0 : 0 ≤ p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped) :
    taskTable p B E M τ (fun v _ r => polynomialAuxCutoff4 HP.θ v r) =
      taskClamped p B E M b τ (fun v _ r => polynomialAuxCutoff4 HP.θ v r) := by
  obtain ⟨_, hF⟩ := exists_aux_rowFunction HP
  funext σ x y
  exact taskTable_eq_taskClamped hF le_rfl
    (by intros; rfl) hb hζ0 hζ1 hE τ σ x y

open Classical in
/-- Removing every correction port into an overfull column preserves the estimator's
values. Each exposed precursor has auxiliary score one before the incoming gate. -/
theorem rowEst_zero_of_correction_overfull {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (p : EstimatorParams) (M b : ℕ) (τ : RowTask P HP) (hτ : τ.detectors.isSome = true)
    (hb : HP.θ + 64 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ0 : 0 ≤ p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped)
    (σ : Environment P 3) (y : ZMod P) (entry rank : ZMod P → ℝ) :
    let a (x : ZMod P) := taskClampedState p B E M b τ σ x
    let terminals : Finset (ZMod P) := {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z}
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P HP) σ x}
    let precursor := sources.filter fun x =>
      y ∈ terminals ∧ RowAccessClass.correction.Admits HP.θ (entry x) (rank x)
    (∀ x ∈ precursor, |(a x).row y 0 - entry x| ≤ HP.θ / 10000) →
    (∀ x ∈ precursor,
      |firstRank terminals HP.K (a x).defaultValue (a x).row - rank x| ≤ HP.θ / 10000) →
    colCap HP < precursor.card → ∀ x, rowEst p B E M τ σ x y = 0 := by
  intro a terminals sources precursor he hr hcard x
  have hτ₁ : HP.τ₁ ≤ 1 := by rw [HP.τ₁_eq]; norm_num
  have hgate : taskGate p B E M τ σ y = 0 := by
    rw [taskGate, taskAuxClamped_eq p M b τ hb hζ0 hζ1 hE]
    refine columnGate_eq_zero_of_card_le colCap_pos hτ₁
      (fun r hr => HP.incomingCutoff_zero hr) σ y hcard.le ?_ ?_
    · intro z hz
      exact (mem_filter.mp (mem_filter.mp hz).1).2
    · intro z hz
      have h := (mem_filter.mp hz).2.2
      exact (RowAccessClass.auxiliary_one_of_correction HP.θ_pos (he z hz) (hr z hz) h).ge
  simp [rowEst, hτ, hgate]

open Classical in
/-- A scored tour counts the sources in a positive bucket when the exposure test covers
all nonzero scores. The clamped row and padded rank certify the unique exposed
ordinal of each source, and the tour reaches the target through that ordinal. -/
theorem marks_taskClamped_scoreBucket {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    {N : ℕ} [NeZero N] (Q : PortSystem B E N) (p : EstimatorParams) (τ : RowTask P HP)
    {M : ℕ} (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (σ : Environment P 3) (y : ZMod P) (keep : ZMod P → ℕ → ℕ → Bool) (b : ℕ)
    (hkeep : ∀ x, τ.frame.X (copyBase P HP) σ x → ∀ j < groups M,
      (descriptorCandidateRow Q p τ M hcover σ x (keep x)).Tests
        (compatibleCapacity HP.K (groups M)) (fun _ => HP.K) (dyadicFloor p.η (groups M))
        (clampRange b M) j)
    {S κ ι φ β : Type} (motion : Tour S κ ι φ β)
    {LegalMotion : κ → Prop} {LegalCursor : S → Prop}
    (hs : motion.Sound LegalMotion LegalCursor)
    (cursor : ZMod P ↪ S)
    (start : ZMod P → Fin (compatibleCapacity HP.K 1 0) → κ → Prop)
    (target : κ) (htarget : LegalMotion target) (hy : LegalCursor (cursor y)) {h : ℕ}
    (hb : motion.Below h (cursor y, target))
    (read : ZMod P → ℕ → Dig) (readPort : κ → S → ℕ → Dig)
    (eligible : S → κ → Prop) (t : ℕ) {q : ℕ}
    (hq : 0 < q) (classify : RowAccessClass)
    (entry : ZMod P → ZMod P → ℝ) (rank : ZMod P → ℝ) :
    let a (x : ZMod P) := taskClampedState p B E M b τ σ x
    let terminals : Finset (ZMod P) := {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z}
    let port (x : ZMod P) (i : Fin (compatibleCapacity HP.K 1 0)) :=
      classify.position HP.θ (entry x) (rank x)
        ((descriptorCandidateRow Q p τ M hcover σ x (keep x)).pos
          (compatibleCapacity HP.K (groups M)) (groups M)) i.val
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P HP) σ x}
    (∀ x ∈ sources, |(a x).row y 0 - entry x y| ≤ HP.θ / 10000) →
    (∀ x ∈ sources,
      |firstRank terminals HP.K (a x).defaultValue (a x).row - rank x| ≤ HP.θ / 10000) →
    (∀ x ∈ sources, streamVal (fun j => (read x j).val) ≠ 0 →
      classify.Admits HP.θ (entry x y) (rank x)) →
    (∀ s a, LegalMotion a ∧ LegalCursor s ∧ motion.mark a = true ∧
      motion.Reach (s, a) (cursor y, target) ∧ eligible s a ↔
        ∃ x ∈ sources, s = cursor x ∧ ∃ i, port x i = some y ∧ start x i a) →
    (∀ s a, ¬eligible s a → streamVal (fun j => (readPort a s j).val) = 0) →
    (∀ x i, x ∈ sources → port x i = some y → ∃! a, start x i a) →
    (∀ x a, x ∈ sources → eligible (cursor x) a → readPort a (cursor x) = read x) →
    ((ScoreTerminalTour.tour motion t readPort).marks true
      (h + (2 * (t + 5) + 2)) ((q, cursor y), .motion target)).length =
      #{x ∈ sources | scoreWord (read x) t = q} := by
  intro a terminals port sources he hr hadmits hreach hzero hstart hreadPort
  apply ScoreTerminalTour.marks_sourceBucket_length_of_starts motion t readPort hs htarget hy hb
    sources (fun x a => ∃ i, port x i = some y ∧ start x i a) cursor read eligible
    hreach ?_ ?_ ?_ true
  · intro s a hw
    by_contra hn
    exact hq.ne' (hw.symm.trans (scoreWord_eq_zero (hzero s a hn) t))
  · intro x a hx ha
    exact hreadPort x a hx ((hreach (cursor x) a).mpr ⟨x, hx, rfl, ha⟩).2.2.2.2
  · intro x hx hw
    have hn : streamVal (fun j => (read x j).val) ≠ 0 := by
      intro hz
      exact hq.ne' (hw.symm.trans (scoreWord_eq_zero hz t))
    have hlist := descriptorCandidateRow_final_posList Q p τ hcover σ x (keep x) b
      (hkeep x (mem_filter.mp hx).2)
    obtain ⟨i, hi, hindex⟩ :=
      (RowAccessClass.existsUnique_position HP.θ_pos hlist (entry x) (rank x) y
        (he x hx) (hr x hx)).mpr
        (hadmits x hx hn)
    obtain ⟨k, hk, hnode⟩ := hstart x i hx hi
    refine ⟨k, ⟨i, hi, hk⟩, ?_⟩
    rintro u ⟨j, hj, hu⟩
    obtain rfl := hindex j hj
    exact hnode u hu

open Classical in
/-- The task's incoming gate uses saturated counts of rounded auxiliary scores before the gate
is applied. The score streams evaluate the clamped rows. -/
theorem taskGateDigits_value {P : ℕ} [Fact P.Prime] {B : HierarchyBase concreteParams}
    {E : ℕ → Estimates P concreteParams} (p : EstimatorParams) (M b : ℕ)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (y : ZMod P)
    (hb : concreteParams.θ + 64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ b) (hζ0 : 0 ≤ p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped)
    (count : ℕ → ℕ → ℕ) (read : ZMod P → ℕ → Dig) :
    let score x := taskClamped p B E M b τ
      (fun v _ r => polynomialAuxCutoff4 concreteParams.θ v r) σ x y
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P concreteParams) σ x}
    (∀ t q, 0 < q → q ≤ 2 ^ t →
      count t q = min (colCap concreteParams) #{x ∈ sources | scoreWord (read x) t = q}) →
    (∀ x, (streamVal fun t => (read x t).val) = score x) →
    (streamVal fun t =>
      (columnGateFromRankDigits (scoreBucketRankDigit count (colCap concreteParams)) t).val) =
      taskGate p B E M τ σ y := by
  intro score sources hcount hread
  rw [taskGate, taskAuxClamped_eq p M b τ hb hζ0 hζ1 hE, columnGate]
  have hs x : score x ≤ 1 := polynomialAuxCutoff4_le_one _ _ _
  have hval := streamVal_scoreBucketRankDigit sources read colCap_pos count hcount
    (fun x _ => (hread x).trans_le (hs x))
  simp_rw [hread] at hval
  refine columnGateFromRankDigits_value _ ?_ hval
  rw [abs_of_nonneg Finset.kthLargest_nonneg]
  exact Finset.kthLargest_le (by norm_num) fun x _ => hs x

end Matrix.HierarchyParams.H4RankEnvironment
