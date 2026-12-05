/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.OneTimeSignature.Concrete
public import CslibFrontier.Crypto.Computational.MerkleTree.Concrete
public import CslibFrontier.Crypto.Computational.TreeSignature.Concrete
public import CslibFrontier.Crypto.Computational.Stretch.Concrete
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Mathlib.Tactic.NormNum

/-!
# Checked tests for conditional concrete Lamport, Merkle, tree-signature, and PRG-stretch steps

Exercises `CslibFrontier.Crypto.Computational.OneTimeSignature.Concrete`,
`CslibFrontier.Crypto.Computational.MerkleTree.Concrete`,
`CslibFrontier.Crypto.Computational.TreeSignature.Concrete`, and
`CslibFrontier.Crypto.Computational.Stretch.Concrete` through ordinary `module` imports:

1. Non-vacuity: a constant function is not concretely one-way, and a constant hash is not
   concretely collision resistant, below error `1`, against `Game.WithinTimeUpTo`.
2. Concrete admitted-adversary instantiations of the retained conditional reduction steps:
   explicit constant adversaries proved to lie in `Game.WithinTimeUpTo` /
   `Game.WithinOracleTimeUpTo` via `computableInTimeAndSpace_of_const`, together with the
   zero-expansion PRG boundary, zero-query tree-signature transfer, and single-point height-`64`
   tree evaluation via `TreeSignature.succWithin_eufCmaGame_scheme_of_reduction_within`. No test
   assumes `∀ t` transition-only security bounds or proves asymptotic recovery from
   `WithinTimeUpTo`.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteOtsTreeMerkleStretch

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Non-vacuity of the concrete hardness predicates -/

/-- Every uniform strict PPT program runs within some finite number of steps on all auxiliary
inputs of length at most `auxLen n`. -/
private theorem exists_withinTimeUpTo_of_isPPT {β : Type} {output : β ↪ List Bool}
    {program : ℕ → List Bool → ProbComp β} (hprogram : IsPPT output program)
    (auxLen : ℕ → ℕ) (n : ℕ) : ∃ t, Game.WithinTimeUpTo output auxLen n t program := by
  obtain ⟨T, -, hT⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hprogram
  exact ⟨(Finset.range (auxLen n + 1)).sup (T n), T, fun m hm =>
    Finset.le_sup (f := T n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)), hT⟩

/-- Every constant closed program halts within a fixed input-independent step count `t` for every
`auxLen` and security parameter `n`. -/
private theorem exists_const_withinTimeUpTo {β : Type} (output : β ↪ List Bool) (b : β) :
    ∃ t, ∀ auxLen n, Game.WithinTimeUpTo output auxLen n t (fun _ _ => pure b) := by
  obtain ⟨c, hc⟩ :=
    computableInTimeAndSpace_of_const (encIn := encProd encUnary encBits) (encOut := output) b
  exact ⟨c, fun _ _ => ⟨fun _ _ => c, fun _ _ => le_rfl, hc.computesInTimeOn⟩⟩

/-- Every constant oracle program making no oracle calls halts within a fixed step count `t` for
every `pkLen` and security parameter `n`. -/
private theorem exists_const_withinOracleTimeUpTo {Operation β : Type} [DecidableEq Operation]
    [Finite Operation] (output : β ↪ List Bool) (b : β) :
    ∃ t, ∀ pkLen n,
      Game.WithinOracleTimeUpTo (Operation := Operation) output pkLen n t
        (fun _ _ => pure b) := by
  obtain ⟨c, hc⟩ :=
    computableInTimeAndSpace_of_const (encIn := encProd encUnary encBits) (encOut := output) b
  exact ⟨c, fun _ _ =>
    ⟨fun _ _ => c, fun _ _ => le_rfl, hc.computesOracleInTimeOn (Operation := Operation)⟩⟩

/-- The inverter that always answers the empty word. -/
def emptyInverter : Inverter := fun _ _ => pure []

theorem isPPT_emptyInverter : IsPPT encBits emptyInverter :=
  (ComputableInPolyTime.const []).isPPT

/-- The constant function `fun _ => []` is not concretely one-way below error `1`: the empty
answer is always a preimage. -/
theorem not_succWithin_inversionGameOn_const (auxLen : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hε : ∀ n t, ε n t < 1) :
    ¬ Game.SuccWithin
      (fun B n => ProbComp.eval (inversionGameOn (fun _ => []) (fun _ _ => true) B n))
      (Game.WithinTimeUpTo encBits auxLen) ε := by
  intro h
  obtain ⟨t, ht⟩ := exists_withinTimeUpTo_of_isPPT isPPT_emptyInverter auxLen 0
  have hwin := h 0 t emptyInverter ht
  have heval : ProbComp.eval (inversionGameOn (fun _ => []) (fun _ _ => true) emptyInverter 0) =
      PMF.pure true := by
    simp [inversionGameOn, emptyInverter]
  dsimp only at hwin
  rw [heval, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hwin
  exact lt_irrefl _ (hwin.trans_lt (hε 0 t))

/-- The collision finder that always outputs the pair `([], [true])`. -/
def constFinder : CollisionFinder := fun _ _ => pure ([], [true])

theorem isPPT_constFinder : IsPPT (encProd encBits encBits) constFinder :=
  (ComputableInPolyTime.const ([], [true])).isPPT

/-- The constant hash `fun _ _ => []` is not concretely collision resistant below error `1`. -/
theorem not_succWithin_collisionGame_const (auxLen : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hε : ∀ n t, ε n t < 1) :
    ¬ Game.SuccWithin
      (fun B n => ProbComp.eval (collisionGame (fun _ _ => []) (fun _ _ => true) B n))
      (Game.WithinTimeUpTo (encProd encBits encBits) auxLen) ε := by
  intro h
  obtain ⟨t, ht⟩ := exists_withinTimeUpTo_of_isPPT isPPT_constFinder auxLen 0
  have hwin := h 0 t constFinder ht
  have heval : ProbComp.eval (collisionGame (fun _ _ => []) (fun _ _ => true) constFinder 0) =
      PMF.pure true := by
    simp [collisionGame, constFinder, isCollision]
    rfl
  dsimp only at hwin
  rw [heval, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hwin
  exact lt_irrefl _ (hwin.trans_lt (hε 0 t))

/-! ### 2. Concrete admitted-adversary instantiations of the retained conditional transfers -/

/-- Constant zero-query Lamport forger outputting `([], [])`. -/
def constLamportForger : Forger := fun _ _ => pure ([], [])

/-- **Concrete Lamport conditional resource transfer on `constLamportForger`.**

- **Instantiated by this test:** target forger `constLamportForger`, its uniform oracle step
  witness `t₀` covering `pkLen n := 2 * n * (2 * auxLen n + 1)` via
  `exists_const_withinOracleTimeUpTo`, and the public-key length bound `hpkLen` across
  `(lamportScheme f hf).keyGen n` via `length_pk_lamportKeyGen_le`.
- **Still assumed as parameters:** function `(f, hf, hfLen)`, inversion domain `valid` (`hvalid`),
  concrete inversion security `hOW`, and the reduction-time transfer `hred` mapping target
  forgers to `lamportInverter f hf A`. -/
theorem lamport_constForger_concreteTransfer {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {valid : ℕ → List Bool → Bool}
    {auxLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hfLen : ∀ n (x : List Bool), x.length = n → (f x).length ≤ auxLen n)
    (hOW : Game.SuccWithin (fun B n => ProbComp.eval (inversionGameOn f valid B n))
      (Game.WithinTimeUpTo encBits auxLen) ε)
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    (redTime : ℕ → ℕ → ℕ)
    (hred : ∀ n t (A : Forger),
      Game.WithinOracleTimeUpTo (encProd encBits encBits)
        (fun m => 2 * m * (2 * auxLen m + 1)) n t A →
      Game.WithinTimeUpTo encBits auxLen n (redTime n t) (lamportInverter f hf A)) :
    ∃ t₀, ∀ n, Game.succProbability
        (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame constLamportForger n)) ≤
      (dyadicSize (2 * n) : ℝ≥0) * ε n (redTime n t₀) := by
  obtain ⟨t₀, ht₀⟩ :=
    exists_const_withinOracleTimeUpTo (Operation := Unit) (encProd encBits encBits) ([], [])
  have hpkLen : ∀ n keys, keys ∈ (ProbComp.eval ((lamportScheme f hf).keyGen n)).support →
      keys.1.length ≤ 2 * n * (2 * auxLen n + 1) :=
    fun n _ hkeys => length_pk_lamportKeyGen_le f (hfLen n) hkeys
  have hsucc := succWithin_eufOneTimeGame_lamport_of_reduction_within hf hOW hvalid hfLen hpkLen
    redTime hred
  exact ⟨t₀, fun n => hsucc n t₀ constLamportForger
    (ht₀ (fun m => 2 * m * (2 * auxLen m + 1)) n)⟩

/-- Constant Merkle position-binding adversary returning `([], 0, ⟨[], []⟩, ⟨[false], []⟩)`. -/
def constBindingAdversary : MerkleBindingAdversary :=
  fun _ _ => pure ⟨[], 0, ⟨[], []⟩, ⟨[false], []⟩⟩

/-- **Concrete Merkle conditional resource transfer on `constBindingAdversary`.**

- **Instantiated by this test:** target binding adversary `constBindingAdversary` and its concrete
  halting step witness `t₀` on `(fun n => n)`-bit keys via `exists_const_withinTimeUpTo`.
- **Still assumed as parameters:** hash `(H, hlen)`, `leafSpace`, concrete collision resistance
  `hCR`, and reduction-time transfer `hred` for `merkleCollisionFinder H`. -/
theorem merkle_constAdversary_concreteTransfer {H : List Bool → List Bool → List Bool}
    {leafSpace : ℕ → List Bool → Bool} (hlen : ∀ k x, (H k x).length = k.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hCR : Game.SuccWithin
      (fun B n => ProbComp.eval (collisionGame H (merkleHashDomain leafSpace) B n))
      (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)) ε)
    (redTime : ℕ → ℕ → ℕ)
    (hred : ∀ n t (A : MerkleBindingAdversary),
      Game.WithinTimeUpTo encMerkleBindingOutput (fun n => n) n t A →
      Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n) n (redTime n t)
        (merkleCollisionFinder H A)) :
    ∃ t₀, ∀ n, Game.succProbability
        (ProbComp.eval (merkleBindingGame H leafSpace constBindingAdversary n)) ≤
      ε n (redTime n t₀) := by
  obtain ⟨t₀, ht₀⟩ :=
    exists_const_withinTimeUpTo encMerkleBindingOutput ⟨[], 0, ⟨[], []⟩, ⟨[false], []⟩⟩
  have hsucc := succWithin_merkleBindingGame_of_reduction_within hlen hCR redTime hred
  exact ⟨t₀, fun n => hsucc n t₀ constBindingAdversary (ht₀ (fun n => n) n)⟩

/-- Constant distinguisher always returning `true`. -/
def constTrueDistinguisher : Distinguisher := fun _ _ => pure true

/-- **Concrete PRG-stretch conditional resource transfer on `constTrueDistinguisher`.**

- **Instantiated by this test:** target distinguisher `constTrueDistinguisher` and its concrete
  halting step witness `t₀` on `(fun n => n + count n)`-bit words via
  `exists_const_withinTimeUpTo`.
- **Still assumed as parameters:** one-bit generator `generator` with length invariant `hlen`,
  expansion count `count`, concrete one-bit security `hprg`, and reduction-time transfer `hred` for
  `PRGStretch.reduction generator count`. -/
theorem stretch_constDistinguisher_concreteTransfer {generator : List Bool → List Bool}
    (hlen : ∀ n (seed : List Bool), seed.length = n → (generator seed).length = n + 1)
    (count : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun n => n + 1) a n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) ε)
    (redTime : ℕ → ℕ → ℕ)
    (hred : ∀ n t (a : Distinguisher),
      Game.WithinTimeUpTo encBool (fun n => n + count n) n t a →
      Game.WithinTimeUpTo encBool (fun n => n + 1) n (redTime n t)
        (PRGStretch.reduction generator count a)) :
    ∃ t₀, ∀ n, Game.advantage
        (ProbComp.eval (prgRealGame (PRGStretch.stretch generator count) constTrueDistinguisher n))
        (ProbComp.eval (prgIdealGame (fun n => n + count n) constTrueDistinguisher n)) ≤
      (2 ^ (Nat.log 2 (count n) + 1) : ℕ) * ε n (redTime n t₀) := by
  obtain ⟨t₀, ht₀⟩ := exists_const_withinTimeUpTo encBool true
  have hind := PRGStretch.indistinguishableWithin_stretch_of_reduction_within hlen hprg count
    redTime hred
  exact ⟨t₀, fun n => hind n t₀ constTrueDistinguisher (ht₀ (fun n => n + count n) n)⟩

/-- Zero expansions of any generator leave every distinguisher with advantage exactly `0`. -/
theorem stretch_zero_expansions (generator : List Bool → List Bool) (adversary : Distinguisher)
    (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prgRealGame (PRGStretch.stretch generator fun _ => 0) adversary n))
        (ProbComp.eval (prgIdealGame (fun n => n + 0) adversary n)) = 0 :=
  le_antisymm (PRGStretch.indistinguishableWithin_stretch_zero generator
    (fun _ (_ : Unit) _ => True) n () adversary trivial) zero_le

/-- **Zero-query concrete tree-signature conditional resource transfer on `constLamportForger`.**

- **Instantiated by this test:** zero-query target forger `constLamportForger`, its concrete oracle
  halting-time witness `t₀` via `exists_const_withinOracleTimeUpTo`, its exact `0`-query bound
  `OracleComp.IsCostBounded.pure`, `slotBound := fun _ => 0` with `0 * depth n ≤ 0`, and
  vanishing birthday term `(0 : ℝ≥0) / 2 ^ (depth n + 1) = 0`.
- **Still assumed as parameters:** indexed scheme `S`, seeded interface `T`, PRF family `family`,
  schedules `depth`/`N`/`inv`/`sigCap`/`pkLen`/`treePkLen` and their invariants, concrete security
  `hprf`/`hsig`, and reduction-budget transfers `hprfRed`/`hsigRed`. -/
theorem tree_zeroQueryForger_concreteTransfer (S : IndexedSignatureScheme)
    (T : S.Seeded) (family : List Bool → List Bool → List Bool)
    (depth N inv sigCap pkLen treePkLen : ℕ → ℕ)
    (hcoins : ComputableInPolyTime
      (fun ((k, input, length) : List Bool × List Bool × ℕ) => prfCoins family k input length)
      (encProd encBits (encProd encBits encUnary)) encBits)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcap : ∀ n, 2 ≤ S.capacity n) (hdepth_pos : ∀ n, 1 ≤ depth n)
    (hinv : ∀ n, inv (N n) = n)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (prfRealGame id family B m))
      (fun B m => ProbComp.eval (prfIdealGame id id B m))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    {ε_sig : ℕ → ℕ → ℝ≥0}
    (hsig : Game.SuccWithin (fun B n => ProbComp.eval (S.indexedEufCmaGame B n))
      (Game.WithinOracleTimeUpTo encIndexedSignedMessage pkLen) ε_sig)
    (hpkLen : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, keys.1.length ≤ pkLen n)
    (htreePkLen : ∀ n, ∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
      (encProd encUnary encBits (n, root.1)).length ≤ treePkLen n)
    (hwidth : ∀ n, 2 * depth n + 4 ≤ N n) (hkgBudget : ∀ n, T.keyGenBudget n ≤ N n)
    (hsgBudget : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeSignature.TreeMsg S n msg → T.signBudget keys.2 u msg ≤ N n)
    (hsigCap : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeSignature.TreeMsg S n msg →
      ∀ σ ∈ (ProbComp.eval (S.sign keys.2 u msg)).support, σ.length ≤ sigCap n)
    (prfRes : ℕ → ℕ × ℕ → ℕ × ℕ) (sigTime : ℕ → ℕ × ℕ → ℕ)
    (hprfRed : ∀ n (r : ℕ × ℕ) (A : Forger),
      (Game.WithinOracleTimeUpTo (encProd encBits encBits) treePkLen n r.1 A ∧
        (∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
          (A n (encProd encUnary encBits (n, root.1))).IsQueryBounded r.2) ∧
        r.2 * depth n ≤ 0) →
      Game.WithinTimeAndQueries encBool (N n) (prfRes n r)
        (coinDistinguisher (TreeSignature.treeCoinAdversary S T depth N inv A)))
    (hsigRed : ∀ n (r : ℕ × ℕ) (A : Forger),
      (Game.WithinOracleTimeUpTo (encProd encBits encBits) treePkLen n r.1 A ∧
        (∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
          (A n (encProd encUnary encBits (n, root.1))).IsQueryBounded r.2) ∧
        r.2 * depth n ≤ 0) →
      Game.WithinOracleTimeUpTo encIndexedSignedMessage pkLen n (sigTime n r)
        (TreeSignature.indexedForger S depth (fun _ => 0) sigCap A)) :
    ∃ t₀, ∀ n, Game.succProbability (ProbComp.eval
        ((TreeSignature.scheme S T (prfCoins family) N depth hcoins hN hdepth hcap
          hdepth_pos).eufCmaGame constLamportForger n)) ≤
      ε_prf (N n) (prfRes n (t₀, 0)) + 2 * ε_sig n (sigTime n (t₀, 0)) := by
  obtain ⟨t₀, ht₀⟩ :=
    exists_const_withinOracleTimeUpTo (Operation := Unit) (encProd encBits encBits) ([], [])
  have hsucc := TreeSignature.succWithin_eufCmaGame_scheme_of_reduction_within S T family depth N
    inv (fun _ => 0) sigCap hcoins hN hdepth hcap hdepth_pos hinv hprf hsig hpkLen htreePkLen hwidth
    hkgBudget hsgBudget hsigCap prfRes sigTime hprfRed hsigRed
  refine ⟨t₀, fun n => ?_⟩
  have hbound := hsucc n (t₀, 0) constLamportForger
    ⟨ht₀ treePkLen n, fun _ _ => OracleComp.IsCostBounded.pure _ _, by simp⟩
  have hdy : dyadicSize 0 = 2 := by rw [dyadicSize]; norm_num
  simpa [hdy] using hbound

/-- **Single-point height-`64` tree-signature evaluation via
`TreeSignature.succWithin_eufCmaGame_scheme_of_reduction_within`.**

- **Instantiated by this test:** depth schedule `depth := fun _ => 64`, slot budget
  `slotBound := fun _ => 2 ^ 20 * 64`, query bound `Q = 2 ^ 20` meeting `2 ^ 20 * 64 ≤ slotBound
  128`, exact `dyadicSize (2 ^ 20 * 64) = 2 ^ 27`, and the birthday dominator `(2 ^ 20) ^ 2 / 2 ^ 65
  + (1 + 2 ^ 27) / 2 ^ 128 ≤ 2 ^ (-24)` through the real conditional theorem.
- **Still assumed as parameters:** scheme/schedule invariants (`S`, `T`, `family`, `N`, `inv`,
  `sigCap`, `pkLen`, `treePkLen`), concrete security `hprf`/`hsig`, reduction transfers
  `hprfRed`/`hsigRed`, a target `(t, 2 ^ 20)`-admitted forger `adversary` (`ht`, `hq`), and the
  single-point mapped error bounds `hPrfPt`/`hSigPt` at `(prfRes 128 (t, 2 ^ 20), sigTime 128
  (t, 2 ^ 20))` (never quantifying over all time budgets). -/
theorem tree_height64_concreteTransfer (S : IndexedSignatureScheme)
    (T : S.Seeded) (family : List Bool → List Bool → List Bool)
    (N inv sigCap pkLen treePkLen : ℕ → ℕ)
    (hcoins : ComputableInPolyTime
      (fun ((k, input, length) : List Bool × List Bool × ℕ) => prfCoins family k input length)
      (encProd encBits (encProd encBits encUnary)) encBits)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hdepth : ComputableInPolyTime (fun _ : ℕ => 64) encUnary encUnary)
    (hcap : ∀ n, 2 ≤ S.capacity n) (hdepth_pos : ∀ n, 1 ≤ (fun _ : ℕ => 64) n)
    (hinv : ∀ n, inv (N n) = n)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (prfRealGame id family B m))
      (fun B m => ProbComp.eval (prfIdealGame id id B m))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    {ε_sig : ℕ → ℕ → ℝ≥0}
    (hsig : Game.SuccWithin (fun B n => ProbComp.eval (S.indexedEufCmaGame B n))
      (Game.WithinOracleTimeUpTo encIndexedSignedMessage pkLen) ε_sig)
    (hpkLen : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, keys.1.length ≤ pkLen n)
    (htreePkLen : ∀ n, ∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
      (encProd encUnary encBits (n, root.1)).length ≤ treePkLen n)
    (hwidth : ∀ n, 2 * 64 + 4 ≤ N n) (hkgBudget : ∀ n, T.keyGenBudget n ≤ N n)
    (hsgBudget : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeSignature.TreeMsg S n msg → T.signBudget keys.2 u msg ≤ N n)
    (hsigCap : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeSignature.TreeMsg S n msg →
      ∀ σ ∈ (ProbComp.eval (S.sign keys.2 u msg)).support, σ.length ≤ sigCap n)
    (prfRes : ℕ → ℕ × ℕ → ℕ × ℕ) (sigTime : ℕ → ℕ × ℕ → ℕ)
    (hprfRed : ∀ n (r : ℕ × ℕ) (A : Forger),
      (Game.WithinOracleTimeUpTo (encProd encBits encBits) treePkLen n r.1 A ∧
        (∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
          (A n (encProd encUnary encBits (n, root.1))).IsQueryBounded r.2) ∧
        r.2 * 64 ≤ 2 ^ 20 * 64) →
      Game.WithinTimeAndQueries encBool (N n) (prfRes n r)
        (coinDistinguisher (TreeSignature.treeCoinAdversary S T (fun _ => 64) N inv A)))
    (hsigRed : ∀ n (r : ℕ × ℕ) (A : Forger),
      (Game.WithinOracleTimeUpTo (encProd encBits encBits) treePkLen n r.1 A ∧
        (∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
          (A n (encProd encUnary encBits (n, root.1))).IsQueryBounded r.2) ∧
        r.2 * 64 ≤ 2 ^ 20 * 64) →
      Game.WithinOracleTimeUpTo encIndexedSignedMessage pkLen n (sigTime n r)
        (TreeSignature.indexedForger S (fun _ => 64) (fun _ => 2 ^ 20 * 64) sigCap A))
    (adversary : Forger) {t : ℕ}
    (ht : Game.WithinOracleTimeUpTo (encProd encBits encBits) treePkLen 128 t adversary)
    (hq : ∀ root ∈ (ProbComp.eval (S.keyGen 128)).support,
      (adversary 128 (encProd encUnary encBits (128, root.1))).IsQueryBounded (2 ^ 20))
    (hPrfPt : ε_prf (N 128) (prfRes 128 (t, 2 ^ 20)) ≤ 1 / 2 ^ 128)
    (hSigPt : ε_sig 128 (sigTime 128 (t, 2 ^ 20)) ≤ 1 / 2 ^ 128) :
    Game.succProbability (ProbComp.eval
        ((TreeSignature.scheme S T (prfCoins family) N (fun _ => 64) hcoins hN hdepth hcap
          hdepth_pos).eufCmaGame adversary 128)) ≤
      1 / 2 ^ 24 := by
  have hsucc := TreeSignature.succWithin_eufCmaGame_scheme_of_reduction_within S T family
    (fun _ => 64) N inv (fun _ => 2 ^ 20 * 64) sigCap hcoins hN hdepth hcap hdepth_pos hinv hprf
    hsig hpkLen htreePkLen hwidth hkgBudget hsgBudget hsigCap prfRes sigTime hprfRed hsigRed
  have hbound := hsucc 128 (t, 2 ^ 20) adversary ⟨ht, hq, le_rfl⟩
  have hdy : dyadicSize (2 ^ 20 * 64) = 2 ^ 27 := by
    rw [dyadicSize, show (2 ^ 20 * 64 : ℕ) = 2 ^ 26 by norm_num, Nat.log_pow (by norm_num)]
  rw [hdy] at hbound
  refine hbound.trans ?_
  calc ε_prf (N 128) (prfRes 128 (t, 2 ^ 20)) +
        ((2 ^ 27 : ℕ) : ℝ≥0) * ε_sig 128 (sigTime 128 (t, 2 ^ 20)) +
        ((2 ^ 20 : ℕ) ^ 2 : ℝ≥0) / 2 ^ (64 + 1)
      ≤ 1 / 2 ^ 128 + ((2 ^ 27 : ℕ) : ℝ≥0) * (1 / 2 ^ 128) +
          ((2 ^ 20 : ℕ) ^ 2 : ℝ≥0) / 2 ^ (64 + 1) := by gcongr
    _ ≤ 1 / 2 ^ 24 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num

end CslibFrontierTests.Crypto.ConcreteOtsTreeMerkleStretch
