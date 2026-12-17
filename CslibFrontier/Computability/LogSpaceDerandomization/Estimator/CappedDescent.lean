/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedReads
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentTourBounds
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentTourRuns
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateRoute

/-!
# The descent of the positions computed from the reads

The final positions `encodedPos` of a row at budget `M` are computed by a descent
(`PositionDescent`): a number of the last list names, group by group, an entry of the list before
the group or a term of the group, as `Cslib.RowCompression.CandidateRow.route` of the candidate
row with the generated retention bits, guarded by the representative test. A term is the encoded
endpoint `Desc.encodedEndpoint` of a numbered descriptor. Its line follows an exact base port, or
the capped position of a lower row of correction kind (the left factor of a product, the negative
correction, the preparation of a correction row), or enters a child row whose position is again a
final position: the right factor of a product at the midpoint, the copy row at the parent vertex,
or the first row of a preparation or bin. The group code of a record is the logarithm of the slack
of its group.

The moves along base ports and along the capped positions of lower rows are parameters, with
their tokens. When they are valid moves on cursors below `P`, the descent is valid, and its
numbers have `O(d)` digits in a group of slack `d`, paid by the budgets of the rows. When the
reads answer every position by `cappedPositionRead` of themselves (as `cappedReads` do), and their
lookups of lower rows of correction kind and of base ports follow the moves, the final positions
solve the descent. So the forward run of the descent from a port of the root row ends at the sink
exactly at the final position.

## Main definitions

* `DescentRow`: a task at a budget and environment.
* `cappedDescent`: the descent of the final positions computed from the reads.
* `descentVal`: the final positions after each group code, on natural-number cursors.

## Main results

* `descentLine_rec`: the four shapes of the lines of the descent.
* `cappedDescent_valid`: the descent is valid, given valid moves.
* `cappedDescent_budgeted`: the digits of the descent are paid by the budgets of its rows.
* `cappedDescent_solves`: the final positions computed from self-answering reads solve it.
* `cappedDescent_reaches_iff`: the forward run from a port of the root row ends at the sink at
  `y` exactly when the start test admits the port and `y` is its final position.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream
open NormalizedMoments Matrix.FourthRootHierarchyParams Turing.CounterProgram.WithCalls

variable {P : ℕ} [Fact P.Prime]

/-- A row of the descent: a task at a budget and an environment. -/
structure DescentRow (P : ℕ) where
  /-- The task. -/
  task : RowTask P concreteParams
  /-- The budget. -/
  budget : ℕ
  /-- The environment. -/
  env : Environment P 3

namespace DescentRow

/-- The stored call of a row at a port. -/
noncomputable def call (r : DescentRow P) (q : ℕ) : RowCallData concreteParams.m :=
  ⟨.ofTask r.task, r.budget, ofEnv r.env, q⟩

/-- The capacities of the groups of a row. -/
noncomputable def cap (r : DescentRow P) : ℕ → ℕ :=
  compatibleCapacity concreteParams.K (groups r.budget)

/-- The group with code `ℓ`, counted from the last group. -/
def group (r : DescentRow P) (ℓ : ℕ) : ℕ := groups r.budget - 1 - ℓ

/-- The slack of the group with code `ℓ`. -/
def slack (r : DescentRow P) (ℓ : ℕ) : ℕ := dyadicSlack (groups r.budget) (r.group ℓ)

omit [Fact P.Prime] in
/-- The slacks are positive. -/
theorem slack_pos (r : DescentRow P) (ℓ : ℕ) : 0 < r.slack ℓ := dyadicSlack_pos _ _

omit [Fact P.Prime] in
/-- The slack of the group with code `ℓ` is `2 ^ ℓ`. -/
theorem slack_eq (r : DescentRow P) {ℓ : ℕ} (h : ℓ < groups r.budget) : r.slack ℓ = 2 ^ ℓ := by
  unfold slack group dyadicSlack
  congr 1
  omega

omit [Fact P.Prime] in
/-- The slack of the group with code `0` is `1`. -/
theorem slack_zero (r : DescentRow P) : r.slack 0 = 1 := by
  unfold slack group dyadicSlack
  rw [show groups r.budget - (groups r.budget - 1 - 0 + 1) = 0 by omega, pow_zero]

omit [Fact P.Prime] in
/-- The slacks grow with the group code. -/
theorem slack_le_succ (r : DescentRow P) (ℓ : ℕ) : r.slack ℓ ≤ r.slack (ℓ + 1) := by
  unfold slack group dyadicSlack
  exact Nat.pow_le_pow_right (by omega) (by omega)

omit [Fact P.Prime] in
/-- The slacks at most double from one group code to the next. -/
theorem slack_succ_le (r : DescentRow P) (ℓ : ℕ) : r.slack (ℓ + 1) ≤ 2 * r.slack ℓ := by
  unfold slack group dyadicSlack
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

open Classical in
/-- The test that a row is entered at the cursor `z` and port `q`: the cut of its final
positions. -/
noncomputable def enters (r : DescentRow P) (z q : ℕ) : Bool :=
  decide (z < P ∧ r.task.frame.X (copyBase P concreteParams) r.env (z : ZMod P) ∧
    q < compatibleCapacity concreteParams.K 1 0)

end DescentRow

/-- A move that keeps only the steps passing a test of the source and the target. -/
def guardMove (M : Move ℕ) (g : ℕ → ℕ → Bool) : Move ℕ where
  up p x := (M.up p x).filter fun ty => g x ty.2
  down := M.down

section Descent

variable (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin precision K : ℕ)

/-- The candidate row of a row at a cursor, with the retention bits generated by
`ClampedRowDigits.iterate` from the reads. -/
noncomputable def descentCandidates (r : DescentRow P) (x : ZMod P) :
    CandidateRow (univ : Finset (ZMod P)) fun _ _ _ => 0 :=
  ClampedRowDigits.candidateRow (encodedCandidateRow read p N r.task r.budget r.env x)
    concreteParams.K (c + 4 + margin) ηBits r.budget (fun j y ν => read.incrementDigits p
      (.ofTask r.task) concreteParams.k N r.budget P ζBits c margin (ofEnv r.env) x.val j y.val ν)

variable (base : Move ℕ) (low : RowCallData concreteParams.m → Move ℕ) (M₀ tokens : ℕ)
  (admits : ℕ → ℕ → Bool)

/-- A line that enters a child row through the identity, if the row is entered there. -/
noncomputable def enterLine (child : DescentRow P) (q : ℕ) (src fits : ℕ → Bool) :
    DescentLine (DescentRow P) ℕ where
  move := ⟨fun _ x => if src x ∧ child.enters x q then some (0, x) else none,
    fun _ x => some (q, x)⟩
  port := q
  child := some (child, q)
  post := some
  postBack := some
  fits := fits

/-- A line that ends at the capped position of a lower row of correction kind. -/
def lowLine (r : RowCallData concreteParams.m) (src fits : ℕ → Bool) :
    DescentLine (DescentRow P) ℕ where
  move := guardMove (low r) fun x _ => src x
  port := r.port
  child := none
  post := some
  postBack := some
  fits := fits

/-- A line that enters a copy row at the parent vertex of a cursor ending in the symbol `i`, and
appends the symbol `j` to the endpoint. -/
noncomputable def copyLine (child : DescentRow P) (q : ℕ) (i j : Fin (concreteParams.m + 1))
    (src fits : ℕ → Bool) : DescentLine (DescentRow P) ℕ where
  move := ⟨fun _ x => if src x ∧ x % (concreteParams.m + 1) = i.val ∧
      child.enters (x / (concreteParams.m + 1)) q then
      some (0, x / (concreteParams.m + 1)) else none,
    fun _ u => some (q, u * (concreteParams.m + 1) + i.val)⟩
  port := q
  child := some (child, q)
  post u := childNat concreteParams.m P u j
  postBack y := if y % (concreteParams.m + 1) = j.val then some (y / (concreteParams.m + 1))
    else none
  fits := fits

open Classical in
/-- The line of the term `e` of the group with code `ℓ` of a row: none unless the descriptor is
admissible and the row's budget is at most `M₀`. -/
noncomputable def descentLine (r : DescentRow P) (ℓ e : ℕ) :
    Option (DescentLine (DescentRow P) ℕ) :=
  let τ := r.task
  let M := r.budget
  let d := r.slack ℓ
  let D := Desc.ofNat concreteParams.m N d e
  if ℓ < groups M ∧ M ≤ M₀ ∧ D.Admissible p τ M d then
    let k := D.exponent τ.frame.a d
    let tb := D.budget τ.frame.a M d
    let σ' := D.move τ p.walk M d r.env
    let word := wordOfNat 3 (D.steps p.walk τ.frame.a M d) D.word
    let src (x : ℕ) : Bool :=
      decide (x < P) && (RowTaskData.ofTask τ).frame.sourceFits P concreteParams.m word
        (ofEnv r.env) x
    let fits (y : ℕ) : Bool := (RowTaskData.ofTask τ).frame.terminalFits P concreteParams.m
      (D.kind.mask τ.frame) word (ofEnv r.env) y
    let row (t : RowTask P concreteParams) : DescentRow P := ⟨t, tb, σ'⟩
    let first (t : RowTask P concreteParams) : Option (DescentLine (DescentRow P) ℕ) :=
      if D.right % N = 0 then
        some (if t.kind.isCorrection then lowLine low ((row t).call (D.left % N)) src fits
          else enterLine (row t) (D.left % N) src fits)
      else none
    match D.kind with
    | .exact =>
      if D.right % N = 0 ∧ tb ≠ 0 then
        some ⟨guardMove base fun x y => src x &&
          (RowTaskData.ofTask τ).frame.exactTarget P concreteParams.m k (ofEnv σ') y,
          D.left % N, none, some, some, fits⟩
      else none
    | .product => τ.leftKind.map fun κ =>
      let left := (row (τ.left κ)).call (D.left % N)
      ⟨guardMove (low left) fun x z => src x && left.acceptsMidpoint P z &&
          (row (τ.right k)).enters z (D.right % N),
        D.left % N, some (row (τ.right k), D.right % N), some, some, fits⟩
    | .copy i j =>
      if D.right % N = 0 then some (copyLine (row (τ.copy k i j)) (D.left % N) i j src fits)
      else none
    | .prep => if τ.hasPrep then first τ.preparation else none
    | .direct => first (τ.direct k)
    | .neg => first τ.negative
  else none

open Classical in
/-- **The descent of the final positions computed from the reads**, with the moves `base` along
base ports and `low` along the capped positions of lower rows, rows of budget at most `M₀`,
tokens below `tokens`, and the start test `admits`. -/
noncomputable def cappedDescent : PositionDescent (DescentRow P) ℕ where
  groups r := groups r.budget
  route r x ℓ o :=
    if x < P ∧ ℓ < groups r.budget then
      let X := descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)
      (X.route r.cap (r.group ℓ) o).filter fun s =>
        decide (IsRep (X.cand r.cap (r.group ℓ)) (CandidateRow.unroute r.cap (r.group ℓ) s))
    else none
  routeBack r x ℓ s :=
    if x < P ∧ ℓ < groups r.budget then
      let X := descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)
      some #{c' ∈ range (CandidateRow.unroute r.cap (r.group ℓ) s) |
        X.keep (r.group ℓ) c' = true}
    else none
  line := descentLine p N base low M₀
  admits := admits
  ordinals r ℓ := r.cap (r.group ℓ)
  terms r ℓ := descCount concreteParams.m p.walk N (r.slack ℓ)
  tokens := tokens
  ports := compatibleCapacity concreteParams.K 1 0

/-- The final positions of the rows computed from the reads: the position of the number `o` of
the list after the group with code `ℓ`, on natural-number cursors below `P`. -/
noncomputable def descentVal (r : DescentRow P) (x ℓ o : ℕ) : Option ℕ :=
  if x < P then
    ((descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).pos r.cap
      (groups r.budget - ℓ) o).map ZMod.val
  else none

variable {read p N ζBits ηBits c margin precision K}

/-- The final positions of a row are its positions after the last group. -/
theorem encodedPos_eq_pos (r : DescentRow P) (x : ZMod P) :
    encodedPos read p N ζBits ηBits c margin r.task r.budget r.env x =
      (descentCandidates read p N ζBits ηBits c margin r x).pos r.cap (groups r.budget) :=
  ClampedRowDigits.iterate_position _ _ _ _ _ _ _

/-- The terms of the candidate rows are the encoded endpoints of the numbered descriptors. -/
theorem descentCandidates_term (r : DescentRow P) (x : ZMod P) (ℓ e : ℕ) :
    (descentCandidates read p N ζBits ηBits c margin r x).term (r.group ℓ) e =
      ((Desc.ofNat concreteParams.m N (r.slack ℓ) e).encodedEndpoint read.basePort p
        (.ofTask r.task) concreteParams.k N r.budget (r.slack ℓ) P (ofEnv r.env)
        read.position x.val).map Nat.cast := by
  have h := ClampedRowDigits.candidateRow_eq (encodedCandidateRow read p N r.task r.budget r.env x)
    concreteParams.K (c + 4 + margin) ηBits r.budget fun j y ν => read.incrementDigits p
      (.ofTask r.task) concreteParams.k N r.budget P ζBits c margin (ofEnv r.env) x.val j y.val ν
  exact congrArg (fun Y : CandidateRow _ _ => Y.term (r.group ℓ) e) h

omit [Fact P.Prime] in
/-- The encoded endpoints are below `P` when the base ports and the lookups are. -/
theorem encodedEndpoint_lt {m : ℕ} (D : Desc m) {port : ℕ → ℕ → Option ℕ} (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d : ℕ) [NeZero N] (σ : EnvData 3)
    {lookup : RowCallData m → ℕ → Option ℕ} {x y : ℕ}
    (hport : ∀ q y, q < N → port x q = some y → y < P)
    (hlook : ∀ r x y, lookup r x = some y → y < P)
    (h : D.encodedEndpoint port p τ rounds N M d P σ lookup x = some y) : y < P := by
  obtain ⟨visit, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h, -⟩ := Option.filter_eq_some_iff.mp h
  unfold Desc.lineEndpoint at h
  split at h
  · split_ifs at h
    exact hport _ _ (Nat.mod_lt _ (NeZero.pos N)) (Option.filter_eq_some_iff.mp h).1
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact hlook _ _ _ h
  · split_ifs at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    unfold childNat at h
    split_ifs at h with hlt
    cases h
    exact hlt
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h
    exact hlook _ _ _ h

/-- **The shapes of the lines**: a line is at a row of budget at most `M₀`, and it is a leaf along
the base move or the move of a lower row, a product step along the move of a lower row into a
child row entered at the target, a line entering a child row, or a line entering a copy row. The
sources of the moves are below `P`, the ports below `N`, and the child rows have smaller budgets.
-/
theorem descentLine_rec [NeZero N] {Q : DescentLine (DescentRow P) ℕ → Prop} {r : DescentRow P}
    {ℓ e : ℕ} {l : DescentLine (DescentRow P) ℕ} (h : descentLine p N base low M₀ r ℓ e = some l)
    (leaf : ∀ (M : Move ℕ) (g : ℕ → ℕ → Bool) (q : ℕ) (fits : ℕ → Bool),
      (M = base ∨ ∃ R, M = low R) → q < N → (∀ x y, g x y = true → x < P) →
        Q ⟨guardMove M g, q, none, some, some, fits⟩)
    (prod : ∀ (R : RowCallData concreteParams.m) (g : ℕ → ℕ → Bool) (q : ℕ) (c' : DescentRow P)
      (q' : ℕ) (fits : ℕ → Bool), q < N →
        (∀ x y, g x y = true → x < P ∧ c'.enters y q' = true) → c'.budget + r.slack ℓ ≤ r.budget →
          Q ⟨guardMove (low R) g, q, some (c', q'), some, some, fits⟩)
    (enter : ∀ (c' : DescentRow P) (q : ℕ) (src fits : ℕ → Bool), q < N →
      (∀ x, src x = true → x < P) → c'.budget + r.slack ℓ ≤ r.budget → Q (enterLine c' q src fits))
    (copy : ∀ (c' : DescentRow P) (q : ℕ) (i j : Fin (concreteParams.m + 1)) (src fits : ℕ → Bool),
      q < N → (∀ x, src x = true → x < P) → c'.budget + r.slack ℓ ≤ r.budget →
        Q (copyLine c' q i j src fits)) :
    r.budget ≤ M₀ ∧ Q l := by
  unfold descentLine at h
  dsimp only at h
  by_cases hA : ℓ < groups r.budget ∧ r.budget ≤ M₀ ∧
    (Desc.ofNat concreteParams.m N (r.slack ℓ) e).Admissible p r.task r.budget (r.slack ℓ)
  swap
  · simp [hA] at h
  simp only [hA] at h
  refine ⟨hA.2.1, ?_⟩
  have hlt := hA.2.2.budget_add_slack_le
  have hq := Nat.mod_lt (Desc.ofNat concreteParams.m N (r.slack ℓ) e).left (NeZero.pos N)
  have hsrc : ∀ (b : ℕ → Bool) x, (decide (x < P) && b x) = true → x < P := by
    intro b x hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.1
  generalize (Desc.ofNat concreteParams.m N (r.slack ℓ) e).budget r.task.frame.a r.budget
    (r.slack ℓ) = tb at hlt h
  revert h
  cases (Desc.ofNat concreteParams.m N (r.slack ℓ) e).kind with
  | exact =>
    intro h
    dsimp only at h
    split_ifs at h
    cases h
    refine leaf _ _ _ _ (.inl rfl) hq fun x y hg => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact hg.1.1
  | product =>
    intro h
    obtain ⟨κ, -, rfl⟩ := Option.map_eq_some_iff.mp h
    refine prod _ _ _ _ _ _ hq (fun x y hg => ?_) hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact ⟨hg.1.1.1, hg.2⟩
  | copy i j =>
    intro h
    dsimp only at h
    split_ifs at h
    cases h
    exact copy _ _ _ _ _ _ hq (hsrc _) hlt
  | _ =>
    intro h
    dsimp only at h
    split_ifs at h <;> cases h <;>
      first
      | exact enter _ _ _ _ hq (hsrc _) hlt
      | exact leaf _ _ _ _ (.inr ⟨_, rfl⟩) hq fun x _ hg => hsrc _ x hg

/-- The child rows of the lines pay the slack of their group from the budget, and the lines are at
rows of budget at most `M₀`. -/
theorem descentLine_child [NeZero N] {r c' : DescentRow P} {ℓ e q : ℕ}
    {l : DescentLine (DescentRow P) ℕ}
    (h : descentLine p N base low M₀ r ℓ e = some l) (hc : l.child = some (c', q)) :
    c'.budget + r.slack ℓ ≤ r.budget ∧ r.budget ≤ M₀ := by
  refine (descentLine_rec base low M₀ h
    (Q := fun l => l.child = some (c', q) → c'.budget + r.slack ℓ ≤ r.budget)
    ?_ ?_ ?_ ?_).symm.imp_left (· hc)
  · intro _ _ _ _ _ _ _ h
    cases h
  · intro _ _ _ _ _ _ _ _ hlt h
    cases h
    exact hlt
  · intro _ _ _ _ _ _ hlt h
    cases h
    exact hlt
  · intro _ _ _ _ _ _ _ _ hlt h
    cases h
    exact hlt

/-- The rows replayed from a root of budget at most `M₀` have budget at most `M₀`. -/
theorem cappedDescent_row_budget_le [NeZero N] {root w : DescentRow P} (hroot : root.budget ≤ M₀)
    {rs : List PositionDescent.Record}
    (h : (cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits).row root rs =
      some w) : w.budget ≤ M₀ := by
  induction rs generalizing w with
  | nil =>
    cases h
    exact hroot
  | cons r rs ih =>
    obtain ⟨l, hla, q, hq⟩ := PositionDescent.row_cons_eq_some.mp h
    obtain ⟨c₀, hc₀, hl⟩ := PositionDescent.lineAt_eq_some.mp hla
    have := descentLine_child base low M₀ hl hq
    have := ih hc₀
    omega

omit [Fact P.Prime] in
/-- The capacity of the first group code of a row is that of a row with one group. -/
theorem DescentRow.cap_group_zero (r : DescentRow P) :
    r.cap (r.group 0) = compatibleCapacity concreteParams.K 1 0 := by
  simp only [DescentRow.cap, DescentRow.group, compatibleCapacity, groups, Nat.add_sub_cancel,
    Nat.sub_zero, dyadicSlack_last]

/-- The number of terms of a group of the candidate rows. -/
theorem descentCandidates_terms (r : DescentRow P) (x : ZMod P) (j : ℕ) :
    (descentCandidates read p N ζBits ηBits c margin r x).terms j =
      descCount concreteParams.m p.walk N (dyadicSlack (groups r.budget) j) := by
  have h := ClampedRowDigits.candidateRow_eq (encodedCandidateRow read p N r.task r.budget r.env x)
    concreteParams.K (c + 4 + margin) ηBits r.budget fun j y ν => read.incrementDigits p
      (.ofTask r.task) concreteParams.k N r.budget P ζBits c margin (ofEnv r.env) x.val j y.val ν
  exact congrArg (fun Y : CandidateRow _ _ => Y.terms j) h

omit [Fact P.Prime] in
/-- A step of a guarded move with a valid underlying move, from a port below the token bound: it
is undone by the inverse move, and its token, source and target are in range. -/
theorem guardMove_up {tokens : ℕ} {M : Move ℕ} {g : ℕ → ℕ → Bool}
    (hM : M.Valid tokens (· < P)) (hg : ∀ x y, g x y = true → x < P) {q x t y : ℕ}
    (hq : q < tokens) (h : (guardMove M g).up q x = some (t, y)) :
    (guardMove M g).down t y = some (q, x) ∧ t < tokens ∧ x < P ∧ y < P := by
  obtain ⟨hu, hgy⟩ := Option.filter_eq_some_iff.mp h
  have hx := hg _ _ hgy
  obtain ⟨ht, hy, hd⟩ := hM.up_eq hq hx hu
  exact ⟨hd, ht, hx, hy⟩

/-- **The descent of the final positions is valid** on cursors below `P`, when the base move and
the moves of the lower rows are valid with tokens below `tokens`, the ports are below `tokens`,
and the start test admits only ports of the first group. -/
theorem cappedDescent_valid [NeZero N] (hbaseV : base.Valid tokens (· < P))
    (hlowV : ∀ R, (low R).Valid tokens (· < P)) (hN : N ≤ tokens)
    (hadm : ∀ x i, admits x i = true → i < compatibleCapacity concreteParams.K 1 0)
    (root : DescentRow P) :
    (cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits).Valid root
      (· < P) := by
  have hM : ∀ M : Move ℕ, (M = base ∨ ∃ R, M = low R) → M.Valid tokens (· < P) := by
    rintro M (rfl | ⟨R, rfl⟩)
    exacts [hbaseV, hlowV R]
  have htok : 0 < tokens := lt_of_lt_of_le (NeZero.pos N) hN
  have henters : ∀ {w : DescentRow P} {z q : ℕ}, w.enters z q = true →
      z < P ∧ q < compatibleCapacity concreteParams.K 1 0 := by
    intro w z q h
    simp only [DescentRow.enters, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.2⟩
  refine ⟨?route_back, ?route_inl, ?route_inr, ?down_up, ?child_up, ?postBack_post, ?admits,
    ?cursor_up, ?cursor_post⟩
  case route_back =>
    intro w x ℓ o s h
    simp only [cappedDescent] at h ⊢
    split_ifs at h ⊢ with hc
    obtain ⟨h, -⟩ := Option.filter_eq_some_iff.mp h
    rw [(CandidateRow.route_eq_some_iff.mp h).2.2.2]
  case route_inl =>
    intro w x ℓ o o' h
    simp only [cappedDescent] at h ⊢
    split_ifs at h with hc
    obtain ⟨h, -⟩ := Option.filter_eq_some_iff.mp h
    have hlt := (CandidateRow.route_eq_some_iff.mp h).2.2.1 o' rfl
    have hg : w.group ℓ = w.group (ℓ + 1) + 1 := by
      cases hj : w.group ℓ with
      | zero => rw [hj] at hlt; exact absurd hlt (Nat.not_lt_zero _)
      | succ j => unfold DescentRow.group at hj ⊢; omega
    rw [hg] at hlt
    refine ⟨?_, hlt⟩
    unfold DescentRow.group at hg
    omega
  case route_inr =>
    intro w x ℓ o e h
    simp only [cappedDescent] at h ⊢
    split_ifs at h with hc
    obtain ⟨h, -⟩ := Option.filter_eq_some_iff.mp h
    have hlt := (CandidateRow.route_eq_some_iff.mp h).1
    rw [CandidateRow.count_eq, descentCandidates_terms] at hlt
    simp only [CandidateRow.unroute] at hlt
    have : w.slack ℓ = dyadicSlack (groups w.budget) (w.group ℓ) := rfl
    rw [this]
    omega
  case down_up =>
    intro w ℓ e t l x y hl hu
    refine (descentLine_rec base low M₀ hl (Q := fun l => ∀ x t y,
      l.move.up l.port x = some (t, y) → l.move.down t y = some (l.port, x) ∧ t < tokens)
      ?_ ?_ ?_ ?_).2 x t y hu
    · intro M g q fits hMb hq hg x t y hu
      have := guardMove_up (hM M hMb) hg (lt_of_lt_of_le hq hN) hu
      exact ⟨this.1, this.2.1⟩
    · intro R g q c' q' fits hq hg _ x t y hu
      have := guardMove_up (hlowV R) (fun x y h => (hg x y h).1) (lt_of_lt_of_le hq hN) hu
      exact ⟨this.1, this.2.1⟩
    · intro c' q src fits _ _ _ x t y hu
      simp only [enterLine] at hu ⊢
      split_ifs at hu
      cases hu
      exact ⟨rfl, htok⟩
    · intro c' q i j src fits _ _ _ x t y hu
      simp only [copyLine] at hu ⊢
      split_ifs at hu with hc
      cases hu
      refine ⟨?_, htok⟩
      rw [← hc.2.1, Nat.div_add_mod']
  case child_up =>
    intro w w' ℓ e t q l x y hl hu hc
    refine (descentLine_rec base low M₀ hl (Q := fun l => ∀ x t y w' q,
      l.move.up l.port x = some (t, y) → l.child = some (w', q) →
        0 < groups w'.budget ∧ q < w'.cap (w'.group 0)) ?_ ?_ ?_ ?_).2 x t y w' q hu hc
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hc
      cases hc
    · intro R g q c' q' fits hq hg _ x t y w' q₀ hu hc
      cases hc
      obtain ⟨-, hgy⟩ := Option.filter_eq_some_iff.mp hu
      refine ⟨Nat.succ_pos _, ?_⟩
      rw [DescentRow.cap_group_zero]
      exact (henters (hg _ _ hgy).2).2
    · intro c' q src fits _ _ _ x t y w' q₀ hu hc
      cases hc
      simp only [enterLine] at hu
      split_ifs at hu with h
      refine ⟨Nat.succ_pos _, ?_⟩
      rw [DescentRow.cap_group_zero]
      exact (henters h.2).2
    · intro c' q i j src fits _ _ _ x t y w' q₀ hu hc
      cases hc
      simp only [copyLine] at hu
      split_ifs at hu with h
      refine ⟨Nat.succ_pos _, ?_⟩
      rw [DescentRow.cap_group_zero]
      exact (henters h.2.2).2
  case postBack_post =>
    intro w ℓ e l x y hl hp
    refine (descentLine_rec base low M₀ hl (Q := fun l => ∀ x y,
      l.post x = some y → l.postBack y = some x) ?_ ?_ ?_ ?_).2 x y hp
    · intro _ _ _ _ _ _ _ x y h
      cases h
      rfl
    · intro _ _ _ _ _ _ _ _ _ x y h
      cases h
      rfl
    · intro _ _ _ _ _ _ _ x y h
      cases h
      rfl
    · intro c' q i j src fits _ _ _ x y h
      simp only [copyLine, childNat] at h ⊢
      split_ifs at h
      cases h
      have hj := j.isLt
      simp [Nat.mul_comm x, Nat.mod_eq_of_lt hj, Nat.mul_add_div,
        Nat.div_eq_of_lt hj]
  case admits =>
    intro x i h
    refine ⟨Nat.succ_pos _, ?_⟩
    change i < root.cap (root.group 0)
    rw [DescentRow.cap_group_zero]
    exact hadm x i h
  case cursor_up =>
    intro w ℓ e t l x y hl hu
    refine (descentLine_rec base low M₀ hl (Q := fun l => ∀ x t y,
      l.move.up l.port x = some (t, y) → (x < P ↔ y < P)) ?_ ?_ ?_ ?_).2 x t y hu
    · intro M g q fits hMb hq hg x t y hu
      have := guardMove_up (hM M hMb) hg (lt_of_lt_of_le hq hN) hu
      exact iff_of_true this.2.2.1 this.2.2.2
    · intro R g q c' q' fits hq hg _ x t y hu
      have := guardMove_up (hlowV R) (fun x y h => (hg x y h).1) (lt_of_lt_of_le hq hN) hu
      exact iff_of_true this.2.2.1 this.2.2.2
    · intro c' q src fits _ _ _ x t y hu
      simp only [enterLine] at hu
      split_ifs at hu
      cases hu
      exact Iff.rfl
    · intro c' q i j src fits _ hsrc _ x t y hu
      simp only [copyLine] at hu
      split_ifs at hu with hc
      cases hu
      have hx := hsrc x hc.1
      exact iff_of_true hx (lt_of_le_of_lt (Nat.div_le_self _ _) hx)
  case cursor_post =>
    intro w ℓ e l x y hl hp
    refine (descentLine_rec base low M₀ hl (Q := fun l => ∀ x y,
      l.post x = some y → (x < P ↔ y < P)) ?_ ?_ ?_ ?_).2 x y hp
    · intro _ _ _ _ _ _ _ x y h
      cases h
      exact Iff.rfl
    · intro _ _ _ _ _ _ _ _ _ x y h
      cases h
      exact Iff.rfl
    · intro _ _ _ _ _ _ _ x y h
      cases h
      exact Iff.rfl
    · intro c' q i j src fits _ _ _ x y h
      simp only [copyLine, childNat] at h
      split_ifs at h with hlt
      cases h
      exact iff_of_true (lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        (Nat.le_add_right _ _)) hlt) hlt

/-- The digits per unit of slack of the numbers of the descent: of the group codes, the walk
numbers, the terms, the tokens and the residuals of a forgotten record. -/
noncomputable def descentDigits (l N tokens : ℕ) : ℕ :=
  4 * (80 * l + 2 * N + kindCount concreteParams.m + 2) + 2 * Nat.size tokens +
    Nat.size (concreteParams.K + 1) + 66

private theorem size_le_of_lt_descCount {l N d e : ℕ} (hd : 0 < d)
    (he : e < descCount concreteParams.m l N d) :
    Nat.size e ≤ 2 * (80 * l + 2 * N + kindCount concreteParams.m + 2) * d := by
  set A := 80 * l + 2 * N + kindCount concreteParams.m + 2
  have h := lt_of_lt_of_le he (descCount_le concreteParams.m l N d)
  have : A * d + A ≤ 2 * A * d := by nlinarith
  exact (Nat.size_le.mpr h).trans this

private theorem size_le_self_slack {ℓ : ℕ} : Nat.size ℓ ≤ 2 ^ ℓ :=
  (Nat.size_le.mpr Nat.lt_two_pow_self).trans Nat.lt_two_pow_self.le

/-- **The digits of the descent are paid by the budgets**: an entered child row has at most the
budget of its row less the slack of the group, and the numbers of a group with slack `d` have at
most `descentDigits p.walk N tokens * d` digits. -/
theorem cappedDescent_budgeted [NeZero N] :
    (cappedDescent (P := P) read p N ζBits ηBits c margin base low M₀ tokens admits).Budgeted
      DescentRow.budget DescentRow.slack (descentDigits p.walk N tokens) := by
  set A := 80 * p.walk + 2 * N + kindCount concreteParams.m + 2 with hA
  have hα : descentDigits p.walk N tokens = 4 * A + 2 * Nat.size tokens +
      Nat.size (concreteParams.K + 1) + 66 := rfl
  have hterm : ∀ (w : DescentRow P) {ℓ e : ℕ}, ℓ < groups w.budget →
      e < descCount concreteParams.m p.walk N (w.slack ℓ) →
        Nat.size ℓ + Nat.size e + Nat.size tokens ≤
          descentDigits p.walk N tokens * w.slack ℓ := by
    intro w ℓ e hℓ he
    have h₁ := size_le_of_lt_descCount (w.slack_pos ℓ) he
    have h₂ : Nat.size ℓ ≤ w.slack ℓ := w.slack_eq hℓ ▸ size_le_self_slack
    have hd := w.slack_pos ℓ
    rw [hα]
    nlinarith
  refine ⟨fun hl hc => (descentLine_child base low M₀ hl hc).1, fun w ℓ => w.slack_pos ℓ,
    ?_, ?_, ?_, ?_⟩
  · rintro w ⟨ℓ, e, t⟩ ⟨hℓ, he, ht⟩
    have h₁ := hterm w (ℓ := ℓ) (e := e) hℓ he
    have h₂ : Nat.size t ≤ Nat.size tokens := Nat.size_le_size ht.le
    change Nat.size ℓ + Nat.size e + Nat.size t ≤ descentDigits p.walk N tokens * w.slack ℓ
    omega
  · intro w ℓ o hℓ ho
    have h₂ : Nat.size ℓ ≤ w.slack ℓ := w.slack_eq hℓ ▸ size_le_self_slack
    have hd := w.slack_pos ℓ
    change o < (concreteParams.K + 1) * 2 ^ (64 * w.slack ℓ) at ho
    have ho' : o < 2 ^ (Nat.size (concreteParams.K + 1) + 64 * w.slack ℓ) := by
      rw [pow_add]
      exact lt_of_lt_of_le ho (Nat.mul_le_mul_right _ (Nat.lt_size_self _).le)
    have := Nat.size_le.mpr ho'
    rw [hα]
    nlinarith
  · intro w ℓ e hℓ he
    have := hterm w hℓ he
    omega
  · intro w ℓ n hℓ hn
    have h₂ : Nat.size ℓ ≤ w.slack ℓ := w.slack_eq hℓ ▸ size_le_self_slack
    have hd := w.slack_pos ℓ
    set T := descCount concreteParams.m p.walk N (w.slack ℓ)
    set B := A * w.slack ℓ + A + Nat.size tokens + 1 with hBdef
    change n ≤ Nat.pair T tokens + 1 at hn
    have hT : T < 2 ^ B := lt_of_le_of_lt (descCount_le _ _ _ _)
      (Nat.pow_lt_pow_right (by norm_num) (by simp only [← hA]; omega))
    have htok : tokens < 2 ^ B := lt_of_lt_of_le (Nat.lt_size_self _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmax : max T tokens + 1 ≤ 2 ^ B := by omega
    have hpair := Nat.pair_lt_max_add_one_sq T tokens
    have hsq : (max T tokens + 1) ^ 2 ≤ 2 ^ (2 * B) := by
      rw [Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hmax 2
    have hB : 1 ≤ 2 ^ (2 * B) := Nat.one_le_two_pow
    have hn' : n < 2 ^ (2 * B + 1) := by rw [pow_succ]; omega
    have hsn := Nat.size_le.mpr hn'
    have h₃ := Nat.le_mul_of_pos_right A hd
    have h₄ := Nat.le_mul_of_pos_right (Nat.size tokens) hd
    rw [hBdef] at hsn
    rw [hα]
    nlinarith

variable
  (hfix : ∀ q, read.position q = cappedPositionRead P read p N ζBits ηBits c margin precision K q)
include hfix

/-- A lookup of a child row that is not of correction kind is its final position, after the
cut. -/
theorem position_eq_descentVal (r : DescentRow P) (hr : r.task.kind.isCorrection = false)
    {q z : ℕ} (hq : q < N) (hz : z < P) :
    read.position (r.call q) z =
      if r.enters z q then descentVal read p N ζBits ηBits c margin r z 0 q else none := by
  have hzv : ((z : ZMod P)).val = z := ZMod.val_natCast_of_lt hz
  have h := cappedPositionRead_ofTask (N := N) read p ζBits ηBits c margin precision K r.task
    r.budget r.env ⟨q, hq⟩ (z : ZMod P)
  rw [hzv] at h
  rw [hfix, DescentRow.call, h, cappedPos]
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  by_cases hX : r.task.frame.X (copyBase P concreteParams) r.env (z : ZMod P) ∧
      q < compatibleCapacity concreteParams.K 1 0
  · have he : r.enters z q = true := by simpa [DescentRow.enters] using ⟨hz, hX⟩
    simp only [hX, and_self, ↓reduceIte, he, descentVal, hz, Nat.sub_zero, ← encodedPos_eq_pos]
  · have he : r.enters z q = false := by simpa [DescentRow.enters, hz] using hX
    simp only [hX, ↓reduceIte, he, Bool.false_eq_true, Option.map_none]

/-- The positions read from self-answering reads are below `P`. -/
theorem position_lt {q : RowCallData concreteParams.m} {x z : ℕ}
    (h : read.position q x = some z) : z < P := by
  rw [hfix, cappedPositionRead] at h
  split_ifs at h
  obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ZMod.val_lt y

variable {base low M₀}
  (hbase : ∀ x q, read.basePort x q = (base.up q x).map Prod.snd)
  (hlow : ∀ r : RowCallData concreteParams.m, r.clock < M₀ → r.task.kind.isCorrection = true →
    ∀ x < P, read.position r x = ((low r).up r.port x).map Prod.snd)

include hbase hlow in
/-- **The encoded endpoint of a term is the endpoint of its line**, with the final positions as
the values of the entered child rows. -/
theorem encodedEndpoint_eq_termVal [NeZero N] (r : DescentRow P) {ℓ e x : ℕ}
    (hM : r.budget ≤ M₀) (hℓ : ℓ < groups r.budget) (hx : x < P) :
    (Desc.ofNat concreteParams.m N (r.slack ℓ) e).encodedEndpoint read.basePort p
        (.ofTask r.task) concreteParams.k N r.budget (r.slack ℓ) P (ofEnv r.env)
        read.position x =
      (cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits).termVal
        (descentVal read p N ζBits ηBits c margin) r ℓ e x := by
  set D := Desc.ofNat concreteParams.m N (r.slack ℓ) e with hD
  simp only [Desc.encodedEndpoint, Desc.visitPrelude, D.visitContext_ofTask,
    PositionDescent.termVal, cappedDescent, descentLine, ← hD]
  by_cases hA : D.Admissible p r.task r.budget (r.slack ℓ)
  · simp only [hA, hℓ, hM, and_self, ↓reduceIte, Option.filter_some]
    have htb : D.budget r.task.frame.a r.budget (r.slack ℓ) < M₀ := by
      have := hA.budget_add_slack_le
      have : 0 < r.slack ℓ := Nat.two_pow_pos _
      omega
    generalize wordOfNat 3 (D.steps p.walk r.task.frame.a r.budget (r.slack ℓ)) D.word = w
    generalize D.budget r.task.frame.a r.budget (r.slack ℓ) = tb at htb ⊢
    generalize D.move r.task p.walk r.budget (r.slack ℓ) r.env = σ'
    unfold Desc.lineEndpoint
    have hfa : (RowTaskData.ofTask r.task).frame.a = r.task.frame.a := rfl
    simp only [hfa]
    by_cases hs : (RowTaskData.ofTask r.task).frame.sourceFits P concreteParams.m w (ofEnv r.env)
        x = true
    · simp only [hs, ↓reduceIte, Option.bind_some]
      have key : ∀ (t : RowTask P concreteParams) (src F : ℕ → Bool), src x = true →
          Option.filter F (if D.right % N = 0 then
            read.position ((DescentRow.mk t tb σ').call (D.left % N)) x else none) =
          (if D.right % N = 0 then some (if t.kind.isCorrection then
              lowLine low ((DescentRow.mk t tb σ').call (D.left % N)) src F
            else enterLine (DescentRow.mk t tb σ') (D.left % N) src F)
            else none).bind fun l =>
              l.endpoint (descentVal read p N ζBits ηBits c margin) x := by
        intro t src F hsrc
        set C := DescentRow.mk t tb σ' with hC
        by_cases h0 : D.right % N = 0
        · simp only [h0, ↓reduceIte, Option.bind_some, DescentLine.endpoint]
          cases hc : t.kind.isCorrection
          · rw [position_eq_descentVal hfix C hc (Nat.mod_lt D.left (NeZero.pos N)) hx]
            by_cases he : C.enters x (D.left % N) = true
            · simp [enterLine, he, hsrc]
            · simp [enterLine, he, hsrc]
          · have hp : (C.call (D.left % N)).port = D.left % N := rfl
            rw [hlow (C.call (D.left % N)) htb hc x hx]
            simp only [↓reduceIte, lowLine, guardMove, hp]
            rcases (low (C.call (D.left % N))).up (D.left % N) x with _ | ⟨t', z⟩
            · rfl
            · simp only [hsrc]
              rfl
        · simp [h0]
      cases hkind : D.kind with
      | exact =>
        dsimp only [DescentLine.endpoint]
        split_ifs with hc
        · rw [hbase]
          rcases hb : base.up (D.left % N) x with _ | ⟨t, y⟩
          · simp [guardMove, hb]
          · simp only [Option.map_some, Option.filter_some, Option.bind_some, guardMove, hb, hx,
              decide_true, hs, Bool.true_and]
            split_ifs <;> simp_all only [Option.filter_some] <;> rfl
        · rfl
      | product =>
        dsimp only [DescentLine.endpoint]
        rw [← RowTaskData.ofTask_resolveLeft]
        cases hl : r.task.leftKind with
        | none => rfl
        | some κ =>
          have hcorr : (r.task.left κ).kind.isCorrection = true :=
            RowKind.isCorrection_of_leftFactor (by rw [← RowTask.leftKind_eq_leftFactor]; exact hl)
          have hlx := hlow ((DescentRow.mk (r.task.left κ) tb σ').call (D.left % N)) htb hcorr x hx
          simp only [Option.map_some, Option.bind_some]
          change Option.filter _ ((Option.filter _ (read.position
            ((DescentRow.mk (r.task.left κ) tb σ').call (D.left % N)) x)).bind fun z =>
              read.position ((DescentRow.mk (r.task.right (D.exponent r.task.frame.a
                (r.slack ℓ))) tb σ').call (D.right % N)) z) = _
          set L := (DescentRow.mk (r.task.left κ) tb σ').call (D.left % N) with hL
          have hLp : L.port = D.left % N := rfl
          rw [hlx, hLp]
          rcases hu : (low L).up (D.left % N) x with _ | ⟨t, z⟩
          · simp [guardMove, hu]
          · have hz : z < P := position_lt hfix (by rw [hlx, hLp, hu]; rfl)
            simp only [guardMove, hu, Option.map_some, Option.filter_some, hx, decide_true, hs,
              Bool.true_and]
            have hpos := position_eq_descentVal hfix (DescentRow.mk (r.task.right (D.exponent
              r.task.frame.a (r.slack ℓ))) tb σ') rfl (Nat.mod_lt (D.right) (NeZero.pos N)) hz
            split
            · rename_i hm
              have hm' : L.acceptsMidpoint P z = true := hm
              simp only [Option.bind_some, hpos, hm', Bool.true_and]
              by_cases he : (DescentRow.mk (r.task.right (D.exponent r.task.frame.a (r.slack ℓ)))
                  tb σ').enters z (D.right % N) = true
              · simp only [he, ↓reduceIte, Option.bind_some]
                cases descentVal read p N ζBits ηBits c margin
                  (DescentRow.mk (r.task.right (D.exponent r.task.frame.a (r.slack ℓ))) tb σ') z 0
                  (D.right % N) <;> rfl
              · simp [he]
            · rename_i hm
              have hm' : ¬ L.acceptsMidpoint P z = true := hm
              simp [hm']
      | copy i j =>
        dsimp only [DescentLine.endpoint, copyLine]
        rw [← RowTaskData.ofTask_copy]
        set C := DescentRow.mk (r.task.copy (D.exponent r.task.frame.a (r.slack ℓ)) i j) tb σ'
          with hC
        have hz : x / (concreteParams.m + 1) < P := lt_of_le_of_lt (Nat.div_le_self _ _) hx
        have hpos := position_eq_descentVal hfix C rfl (Nat.mod_lt D.left (NeZero.pos N)) hz
        by_cases h0 : D.right % N = 0
        · by_cases hi : x % (concreteParams.m + 1) = i.val
          · simp only [h0, hi, and_self, ↓reduceIte, Option.bind_some]
            change Option.filter _ ((read.position (C.call (D.left % N))
              (x / (concreteParams.m + 1))).bind _) = _
            rw [hpos]
            by_cases he : C.enters (x / (concreteParams.m + 1)) (D.left % N) = true
            · simp [he, hx, hs]
            · simp [he, hx, hs]
          · simp [h0, hi]
        · simp [h0]
      | prep =>
        dsimp only
        rw [DescKind.firstRowTask_ofTask]
        by_cases hp : r.task.hasPrep = true
        · simp only [hp, ↓reduceIte, Option.map_some, Option.bind_some]
          exact key _ _ _ (by simp [hx, hs])
        · simp [hp]
      | direct =>
        dsimp only
        rw [DescKind.firstRowTask_ofTask]
        simp only [Option.map_some, Option.bind_some]
        exact key _ _ _ (by simp [hx, hs])
      | neg =>
        dsimp only
        rw [DescKind.firstRowTask_ofTask]
        simp only [Option.map_some, Option.bind_some]
        exact key _ _ _ (by simp [hx, hs])
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.bind_none]
      cases hkind : D.kind <;> dsimp only <;> (try split_ifs) <;> cases r.task.leftKind <;>
        simp [guardMove, enterLine, lowLine, copyLine, hs, DescentLine.endpoint]
  · simp [hA]

open Classical in
include hbase hlow in
/-- **The final positions satisfy the equation of the descent** at rows of budget at most
`M₀`. -/
theorem descentVal_eq [NeZero N] (hbaseV : base.Valid tokens (· < P)) (hN : N ≤ tokens)
    (r : DescentRow P) (hM : r.budget ≤ M₀) (x ℓ o : ℕ) :
    descentVal read p N ζBits ηBits c margin r x ℓ o =
      ((cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits).route r x ℓ o).bind
        fun s => s.elim (descentVal read p N ζBits ηBits c margin r x (ℓ + 1)) fun e =>
          (cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits).termVal
            (descentVal read p N ζBits ηBits c margin) r ℓ e x := by
  by_cases hxl : x < P ∧ ℓ < groups r.budget
  swap
  · have hr : (cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits).route
        r x ℓ o = none := by simp [cappedDescent, hxl]
    rw [hr, Option.bind_none, descentVal]
    split_ifs with hx
    · rw [show groups r.budget - ℓ = 0 by omega]
      rfl
    · rfl
  obtain ⟨hx, hℓ⟩ := hxl
  set X := descentCandidates read p N ζBits ηBits c margin r (x : ZMod P) with hX
  have hj : groups r.budget - ℓ = r.group ℓ + 1 := by unfold DescentRow.group; omega
  have hj' : groups r.budget - (ℓ + 1) = r.group ℓ := by unfold DescentRow.group; omega
  have hroute : (cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits).route
      r x ℓ o = (X.route r.cap (r.group ℓ) o).filter fun s =>
        decide (IsRep (X.cand r.cap (r.group ℓ)) (CandidateRow.unroute r.cap (r.group ℓ) s)) := by
    simp only [cappedDescent, hx, hℓ, and_self, ↓reduceIte, hX]
  rw [hroute]
  simp only [descentVal, hx, ↓reduceIte, ← hX]
  rw [hj, CandidateRow.pos_succ_eq_route]
  rcases hs : X.route r.cap (r.group ℓ) o with _ | s
  · rfl
  have hsplit : CandidateRow.split r.cap (r.group ℓ) (CandidateRow.unroute r.cap (r.group ℓ) s) =
      s := CandidateRow.split_eq_iff.mpr ⟨rfl, (CandidateRow.route_eq_some_iff.mp hs).2.2.1⟩
  simp only [Option.bind_some, Option.filter_some, CandidateRow.repPos]
  by_cases hrep : IsRep (X.cand r.cap (r.group ℓ)) (CandidateRow.unroute r.cap (r.group ℓ) s)
  · simp only [hrep, ↓reduceIte, decide_true, Option.bind_some, CandidateRow.cand_eq_split,
      hsplit]
    cases s with
    | inl o' => simp only [Sum.elim_inl, descentVal, hx, ↓reduceIte, hj', hX]
    | inr e =>
      simp only [Sum.elim_inr, hX, descentCandidates_term, ZMod.val_natCast_of_lt hx]
      rw [← encodedEndpoint_eq_termVal tokens admits hfix hbase hlow r hM hℓ hx, Option.map_map]
      rcases h : (Desc.ofNat concreteParams.m N (r.slack ℓ) e).encodedEndpoint read.basePort p
        (.ofTask r.task) concreteParams.k N r.budget (r.slack ℓ) P (ofEnv r.env)
        read.position x with _ | y
      · rfl
      · have hy : y < P := encodedEndpoint_lt _ _ _ _ _ _ _ _
          (fun q y hq h => by
            rw [hbase] at h
            obtain ⟨⟨t, y'⟩, hu, rfl⟩ := Option.map_eq_some_iff.mp h
            exact (hbaseV.up_eq (by omega) hx hu).2.1)
          (fun _ _ _ h => position_lt hfix h) h
        simp [ZMod.val_natCast_of_lt hy]
  · simp [hrep]

include hbase hlow in
/-- **The final positions computed from self-answering reads solve the descent** from a root of
budget at most `M₀`. -/
theorem cappedDescent_solves [NeZero N] (hbaseV : base.Valid tokens (· < P)) (hN : N ≤ tokens)
    {root : DescentRow P} (hroot : root.budget ≤ M₀) :
    (cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits).Solves root
      (descentVal read p N ζBits ηBits c margin) where
  eq x ℓ o h := descentVal_eq tokens admits hfix hbase hlow hbaseV hN _
    (cappedDescent_row_budget_le base low M₀ tokens admits hroot h) x ℓ o

include hbase hlow in
/-- **The forward run of the descent computes the final positions**: from a port `i` of a root row
of budget at most `M₀`, the run ends at the sink at `y` exactly when the start test admits the
cursor `x` and the port, `x` is below `P`, and `y` is the final position `encodedPos` of the root
at `x` and `i`. -/
theorem cappedDescent_reaches_iff [NeZero N] (hbaseV : base.Valid tokens (· < P))
    (hlowV : ∀ R, (low R).Valid tokens (· < P)) (hN : N ≤ tokens)
    (hadm : ∀ x i, admits x i = true → i < compatibleCapacity concreteParams.K 1 0)
    {root : DescentRow P} (hroot : root.budget ≤ M₀) {x y i : ℕ} :
    (∃ n, ((cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits).tour
        root).stepN n (x, .start i) = some (y, .done [])) ↔
      admits x i = true ∧ x < P ∧
        (encodedPos read p N ζBits ηBits c margin root.task root.budget root.env x i).map
          ZMod.val = some y := by
  have hrank {w w' : DescentRow P} {ℓ e q : ℕ} {l : DescentLine (DescentRow P) ℕ}
      (hl : descentLine p N base low M₀ w ℓ e = some l) (hc : l.child = some (w', q)) :
      w'.budget < w.budget :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (w.slack_pos ℓ)) (descentLine_child base low M₀ hl hc).1
  rw [PositionDescent.reaches_done_iff (cappedDescent_solves tokens admits hfix hbase hlow hbaseV hN
      hroot) (rank := DescentRow.budget) hrank
      (cappedDescent_valid base low M₀ tokens admits hbaseV hlowV hN hadm root)]
  simp only [cappedDescent, descentVal, encodedPos_eq_pos, Nat.sub_zero]
  by_cases hx : x < P
  · simp [hx]
  · simp [hx]

end Descent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
