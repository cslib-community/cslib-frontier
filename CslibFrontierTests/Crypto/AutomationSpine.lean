/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.AEADAutomation
import CslibFrontier.Crypto.Game.Automation
import CslibFrontier.Crypto.Primitives.ByteString.Automation
import CslibFrontier.Languages.Probabilistic.Automation
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# Crypto Automation Spine Tests

Exercises all four pillars of the 4-tier `simp` / `scoped grind` / `scoped grind_pattern`
automation spine (`game_norm`, `ro_simps`, `byte_simps`, `aead_simps`) on multi-step game hops,
until-bad difference bounds, random-oracle and random-permutation cache reasoning, byte-string
endian/block/XOR normal forms, authenticated-encryption security lattices, and a combined
end-to-end multi-hop example.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AutomationSpine

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Pillar 1: `game_norm` and `open scoped Cslib.Crypto.Game` -/

section GameSpine

open scoped Cslib.Crypto.Game

-- Multi-step normal-form simplification via `simp only [game_norm]`.
example (g : Game) :
    Game.advantage g g = 0 ∧
    Game.advantage (g.map Bool.not) (PMF.pure false) = Game.failProbability g ∧
    Game.advantage (PMF.pure true) (g.map Bool.not) = Game.succProbability g ∧
    Game.succProbability (PMF.pure true) = 1 ∧
    Game.succProbability (PMF.pure false) = 0 ∧
    Game.failProbability (PMF.pure true) = 0 ∧
    Game.failProbability (PMF.pure false) = 1 ∧
    Game.failProbability (g.map Bool.not) = Game.succProbability g ∧
    Game.failProbability g + Game.succProbability g = 1 ∧
    (Game.advantage g g : ℝ) = 0 := by
  simp only [game_norm, and_self]

-- Deterministic pure games for arbitrary Boolean `b`.
example (b : Bool) :
    Game.succProbability (PMF.pure b) + Game.failProbability (PMF.pure b) = 1 := by
  rw [Game.succProbability_pure, Game.failProbability_pure]
  cases b <;> simp

-- Four-game multi-hop chain in `ℝ` combining symmetry, triangle inequality, `PMF.pure false`,
-- `Bool.not`, and `[0, 1]` bounds closed directly by `grind`.
example (g₀ g₁ g₂ g₃ : Game) (ε₁ ε₂ ε₃ : ℝ)
    (h₁ : (Game.advantage g₁ g₀ : ℝ) ≤ ε₁)
    (h₂ : (Game.advantage g₁ g₂ : ℝ) ≤ ε₂)
    (h₃ : (Game.advantage (g₃.map Bool.not) (g₂.map Bool.not) : ℝ) ≤ ε₃) :
    (Game.advantage g₀ g₃ : ℝ) ≤ ε₁ + ε₂ + ε₃ ∧
    (0 : ℝ) ≤ Game.advantage g₀ g₃ ∧
    (Game.advantage g₀ g₃ : ℝ) ≤ 1 ∧
    (Game.succProbability g₀ : ℝ) - Game.succProbability g₃ ≤ ε₁ + ε₂ + ε₃ := by
  grind

-- Complementary probability bounds and zero-advantage extensionality via `grind`.
example (g₁ g₂ : Game) (h : Game.advantage g₁ g₂ = 0) :
    g₁ = g₂ ∧
    (Game.succProbability g₁ : ℝ) + Game.failProbability g₂ = 1 ∧
    (0 : ℝ) ≤ Game.failProbability g₁ ∧
    (Game.failProbability g₁ : ℝ) ≤ 1 ∧
    (0 : ℝ) ≤ Game.succProbability g₂ ∧
    (Game.succProbability g₂ : ℝ) ≤ 1 := by
  grind

-- Multi-hop `CloseTo` symmetry, transitivity, monotonicity, `of_one_le`, `of_eq`, `symm_iff`,
-- and `advantage_bind_le_of_closeTo` lift.
example {α : Type} (μ₀ μ₁ μ₂ μ₃ : PMF α) (ε₁ ε₂ : ℝ≥0∞) (δ : ℝ≥0) (test : α → Game)
    (h₁ : CloseTo μ₁ μ₀ ε₁) (h₂ : CloseTo μ₁ μ₂ ε₂) (h₃ : μ₂ = μ₃)
    (hle : ε₁ + ε₂ ≤ δ) (hbig : (1 : ℝ≥0∞) ≤ ε₁ + 1) :
    CloseTo μ₀ μ₃ δ ∧ CloseTo μ₃ μ₀ (ε₁ + 1) ∧ CloseTo μ₂ μ₃ 0 ∧
    Game.advantage (μ₀.bind test) (μ₃.bind test) ≤ δ := by
  have h23 : CloseTo μ₂ μ₃ 0 := CloseTo.of_eq h₃ 0
  have hsym : CloseTo μ₀ μ₁ ε₁ := CloseTo.symm_iff.mp h₁
  have h1 : CloseTo μ₀ μ₃ δ := by grind
  have h2 : CloseTo μ₃ μ₀ (ε₁ + 1) := by grind
  have h3 : Game.advantage (μ₀.bind test) (μ₃.bind test) ≤ δ := by grind
  exact ⟨h1, h2, h23, h3⟩

-- `Indistinguishable`, `IndistinguishableWithError`, and `Negligible` multi-hop chains,
-- congruence equivalences, and eventual-zero negligibility.
example {Adv : Type*} (g₀ g₁ g₂ g₂' : Adv → ℕ → Game) (Adm : Adv → Prop)
    (ε₁ ε₂ : ℕ → ℝ≥0)
    (h01 : Game.IndistinguishableWithError g₁ g₀ Adm ε₁)
    (h12 : Game.IndistinguishableWithError g₁ g₂ Adm ε₂)
    (h22' : ∀ a, Adm a → ∀ n, g₂ a n = g₂' a n)
    (hε₁ : Negligible ε₁)
    (hε₂ : ∀ᶠ n in Filter.atTop, ε₂ n = 0) :
    Game.Indistinguishable g₀ g₂' Adm ∧
    Game.IndistinguishableWithError g₂ g₀ Adm (fun n => ε₁ n + ε₂ n) := by
  have hε₂Neg : Negligible ε₂ := Negligible.of_eventually_zero hε₂
  have h02Err : Game.IndistinguishableWithError g₀ g₂ Adm (fun n => ε₁ n + ε₂ n) := by grind
  have h02 : Game.Indistinguishable g₀ g₂ Adm := by grind
  have h02' : Game.Indistinguishable g₀ g₂' Adm :=
    (Game.Indistinguishable.congr (fun _ _ _ => rfl) h22').mp h02
  have h20Err : Game.IndistinguishableWithError g₂ g₀ Adm (fun n => ε₁ n + ε₂ n) :=
    Game.IndistinguishableWithError.symm_iff.mp h02Err
  exact ⟨h02', h20Err⟩

-- Congruence and reflexivity normal forms for `Indistinguishable`, `IndistinguishableWithError`,
-- `CloseTo`, and `Negligible`.
example {Adv : Type*} (g g' : Adv → ℕ → Game) (Adm : Adv → Prop) (ε δ : ℕ → ℝ≥0)
    (hg : ∀ a, Adm a → ∀ n, g a n = g' a n)
    (hεδ : ∀ n, ε n = δ n) :
    Game.IndistinguishableWithError g g' Adm ε ∧
    Game.Indistinguishable g' g Adm ∧
    (Negligible ε ↔ Negligible δ) ∧
    CloseTo (PMF.pure true) (PMF.pure true) (7 : ℝ≥0∞) := by
  have hrefl : Game.IndistinguishableWithError g g Adm ε := by simp only [game_norm]
  have hcongr : Game.IndistinguishableWithError g g' Adm ε :=
    (Game.IndistinguishableWithError.congr (fun _ _ _ => rfl) hg).mp hrefl
  have hind : Game.Indistinguishable g' g Adm :=
    Game.Indistinguishable.symm_iff.mp
      ((Game.Indistinguishable.congr (fun _ _ _ => rfl) hg).mp (by simp only [game_norm]))
  have hclose : CloseTo (PMF.pure true) (PMF.pure true) (7 : ℝ≥0∞) := by simp only [game_norm]
  exact ⟨hcongr, hind, Negligible.congr_iff hεδ, hclose⟩

end GameSpine

/-! ### Pillar 2: `ro_simps` and Probabilistic / Until-Bad / RO / RP `scoped grind` -/

section ProbabilisticSpine

open scoped Cslib.Probability Cslib.OracleComp Cslib.ProbOracleComp
  Cslib.RandomOracle Cslib.RandomPermutation

-- `Pr[·]` bind/pure/event normal forms via `simp only [ro_simps]`.
example (p : ProbComp Bool) (q : ProbComp ℕ) (g : ℕ → ProbComp ℕ) (f : ℕ → ProbComp Bool)
    (b : Bool) :
    Pr[(pure true : ProbComp Bool)] = 1 ∧
    Pr[(pure false : ProbComp Bool)] = 0 ∧
    Pr[(PMF.pure true : PMF Bool)] = 1 ∧
    Pr[(PMF.pure false : PMF Bool)] = 0 ∧
    Pr[PMF.pure b, (∅ : Set Bool)] = 0 ∧
    Pr[PMF.pure b, (Set.univ : Set Bool)] = 1 ∧
    Pr[((pure 3 : ProbComp ℕ) >>= f) >>= pure] = Pr[f 3] ∧
    Pr[(q >>= g) >>= f] = Pr[q >>= fun n => g n >>= f] ∧
    Pr[p >>= pure] = Pr[p] := by
  simp only [ro_simps, and_self]

-- `PMF.probability_pure` + complement and monotonicity bounds closed by `grind`.
example {α : Type*} (μ : PMF α) (s t : Set α) (hst : s ⊆ t) (b : Bool) :
    Pr[μ, s] ≤ Pr[μ, t] ∧
    Pr[μ, t] ≤ 1 ∧
    0 ≤ Pr[μ, s] ∧
    Pr[μ, s] + Pr[μ, sᶜ] = 1 ∧
    Pr[(PMF.pure b : PMF Bool)] + Pr[(PMF.pure !b : PMF Bool)] = 1 := by
  have hpure : Pr[(PMF.pure b : PMF Bool)] + Pr[(PMF.pure !b : PMF Bool)] = 1 := by
    rw [Probability.PMF.probability_pure, Probability.PMF.probability_pure]
    cases b <;> norm_num
  grind

-- Two-sided `OracleComp.IdenticalUntilBad` and `ProbOracleComp.IdenticalUntilBad` difference hops
-- plus `probability_bad_eq` closed automatically by `grind`.
example {ι σ α : Type} {spec : ι → Type}
    (h₁ h₂ : (q : ι) → StateT σ PMF (spec q)) (bad : σ → Prop)
    (hiub : OracleComp.IdenticalUntilBad h₁ h₂ bad)
    (prog : OracleComp spec α) (s : σ) (next : α × σ → PMF Bool) (B : ℝ)
    (hB : Pr[(OracleComp.interpret h₂ prog).run s, {x | bad x.2}] ≤ B) :
    |(((OracleComp.interpret h₁ prog).run s).bind next true).toReal -
      (((OracleComp.interpret h₂ prog).run s).bind next true).toReal| ≤ B ∧
    Pr[(OracleComp.interpret h₁ prog).run s, {x | bad x.2}] =
      Pr[(OracleComp.interpret h₂ prog).run s, {x | bad x.2}] := by
  have hbad := hiub.probability_bad_eq prog s
  have habs := hiub.abs_sub_le prog s next true
  grind

example {Query State α : Type} {spec : Query → Type}
    (h₁ h₂ : (q : Query) → StateT State PMF (spec q)) (bad : State → Prop)
    (hiub : ProbOracleComp.IdenticalUntilBad h₁ h₂ bad)
    (prog : ProbOracleComp spec α) (s : State) (next : α × State → PMF Bool) (B : ℝ)
    (hB : Pr[ProbOracleComp.runWith h₂ prog s, {x | bad x.2}] ≤ B) :
    |((ProbOracleComp.runWith h₁ prog s).bind next true).toReal -
      ((ProbOracleComp.runWith h₂ prog s).bind next true).toReal| ≤ B ∧
    Pr[ProbOracleComp.runWith h₁ prog s, {x | bad x.2}] =
      Pr[ProbOracleComp.runWith h₂ prog s, {x | bad x.2}] := by
  have hbad := hiub.probability_bad_eq prog s
  have habs := hiub.abs_sub_le prog s next true
  grind

-- `RandomOracle` cache insert/lookup/freshness/idempotence and query-bounded cache length.
example (dist : ℕ → PMF Bool) (cache : List (ℕ × Bool)) (v₁ v₂ : Bool)
    (hfresh : ∀ e ∈ cache, e.1 ≠ 9) :
    RandomOracle.ofList ((1, v₁) :: (2, v₂) :: cache) 1 = some v₁ ∧
    RandomOracle.ofList ((1, v₁) :: (2, v₂) :: cache) 2 = some v₂ ∧
    RandomOracle.ofList ((1, v₁) :: (2, v₂) :: cache) 9 = none ∧
    RandomOracle.answer dist 1 (RandomOracle.ofList ((1, v₁) :: cache)) =
      PMF.pure (v₁, RandomOracle.ofList ((1, v₁) :: cache)) ∧
    RandomOracle.answer dist 4 (Function.update (RandomOracle.ofList cache) 4 (some v₁)) =
      PMF.pure (v₁, Function.update (RandomOracle.ofList cache) 4 (some v₁)) ∧
    Cslib.memoize dist 1 ((1, v₁) :: cache) = PMF.pure (v₁, (1, v₁) :: cache) ∧
    Cslib.memoize dist 1 [] = ((dist 1).bind fun v => PMF.pure (v, [(1, v)])) := by
  have h9 : RandomOracle.ofList cache 9 = none :=
    RandomOracle.ofList_eq_none_of_forall_ne hfresh
  simp only [ro_simps, show (2 : ℕ) ≠ 1 by decide, show (9 : ℕ) ≠ 1 by decide,
    show (9 : ℕ) ≠ 2 by decide, h9, and_self, pmf_norm]

-- `RandomOracle.answer_repeat` idempotence and `length_le_of_mem_support_run_memoize`.
example (dist : ℕ → PMF Bool) (q : ℕ) (cache : RandomOracle.Cache (fun _ : ℕ => Bool))
    (prog : OracleComp (fun _ : ℕ => Bool) Bool) (calls : ℕ)
    (hcalls : prog.IsQueryBounded calls)
    (lcache lcache' : List (ℕ × Bool)) (res : Bool)
    (hmem : (res, lcache') ∈
      ((OracleComp.interpret (Cslib.memoize dist) prog).run lcache).support) :
    (do
      let (a, c₁) ← RandomOracle.answer dist q cache
      let (b, c₂) ← RandomOracle.answer dist q c₁
      pure ((a, b), c₂)) =
    (do
      let (v, c₁) ← RandomOracle.answer dist q cache
      pure ((v, v), c₁)) ∧
    lcache'.length ≤ lcache.length + calls := by
  exact ⟨RandomOracle.answer_repeat dist q cache, by grind⟩

-- `RandomPermutation` forward/inverse cancellation, injectivity, lookup, domain-size bounds, and
-- cache-growth bounds closed by `simp only [ro_simps]` and `grind`.
example {α : Type} [DecidableEq α] [Fintype α] [Nonempty α]
    (π : Equiv.Perm α) (x₁ x₂ y₁ y₂ : α) (cache : RandomPermutation.Cache α)
    (q : RandomPermutation.PermQuery α) (r₁ r₂ : α × RandomPermutation.Cache α)
    (h₁ : r₁ ∈ (RandomPermutation.answer q cache).support)
    (h₂ : r₂ ∈ (RandomPermutation.forgetfulAnswer q cache).support)
    (hneq : y₂ ≠ y₁) :
    RandomPermutation.evalPerm π (.forward (RandomPermutation.evalPerm π (.inverse y₁))) = y₁ ∧
    RandomPermutation.evalPerm π (.inverse (RandomPermutation.evalPerm π (.forward x₁))) = x₁ ∧
    (RandomPermutation.evalPerm π (.forward x₁) = RandomPermutation.evalPerm π (.forward x₂) ↔
      x₁ = x₂) ∧
    (RandomPermutation.evalPerm π (.inverse y₁) = RandomPermutation.evalPerm π (.inverse y₂) ↔
      y₁ = y₂) ∧
    RandomPermutation.cachedAnswer cache (.forward x₁) = cache.lookup x₁ ∧
    RandomPermutation.cachedAnswer cache (.inverse y₁) = RandomPermutation.invLookup cache y₁ ∧
    RandomPermutation.cachedAnswer ([] : RandomPermutation.Cache α) q = none ∧
    RandomPermutation.invLookup ((x₁, y₁) :: cache) y₁ = some x₁ ∧
    RandomPermutation.invLookup ((x₁, y₁) :: cache) y₂ = RandomPermutation.invLookup cache y₂ ∧
    RandomPermutation.freshAnswers cache (.forward x₁) = RandomPermutation.unusedRange cache ∧
    RandomPermutation.freshAnswers cache (.inverse y₁) = RandomPermutation.unusedDomain cache ∧
    RandomPermutation.unusedDomain ([] : RandomPermutation.Cache α) = Finset.univ ∧
    RandomPermutation.unusedRange ([] : RandomPermutation.Cache α) = Finset.univ ∧
    RandomPermutation.freshAnswers ([] : RandomPermutation.Cache α) q = Finset.univ ∧
    Fintype.card α - cache.length ≤ (RandomPermutation.freshAnswers cache q).card ∧
    (RandomPermutation.freshAnswers cache q).card ≤ Fintype.card α ∧
    (RandomPermutation.unusedDomain cache).card ≤ Fintype.card α ∧
    (RandomPermutation.unusedRange cache).card ≤ Fintype.card α ∧
    r₁.2.length ≤ cache.length + 1 ∧
    r₂.2.length ≤ cache.length + 1 := by
  refine ⟨by simp only [ro_simps], by simp only [ro_simps], by simp only [ro_simps],
    by simp only [ro_simps], by simp only [ro_simps], by simp only [ro_simps],
    by simp only [ro_simps], by simp only [ro_simps], by simp only [ro_simps, hneq],
    by simp only [ro_simps], by simp only [ro_simps], by simp only [ro_simps],
    by simp only [ro_simps], by simp only [ro_simps], by grind, by grind,
    by grind, by grind, by grind, by grind⟩

end ProbabilisticSpine

/-! ### Pillar 3: `byte_simps` and `open scoped Cslib.Crypto` -/

section ByteStringSpine

open Cslib.BitString
open scoped Cslib.Crypto

-- Multi-step `FixedBytes`, `pairBlocks`, `bytesToBitsBE`, endian round-trips, and `listBlock`
-- normalization via `simp only [byte_simps]`.
example {w : ℕ} (L R : FixedBytes w) (b : Byte) (xs : List Byte) (i : Fin w) (m : ℕ) :
    FixedBytes.ofListExact L.toList L.length_toList = L ∧
    L.toList[i.val]'(by simp only [byte_simps]; exact i.isLt) = L i ∧
    FixedBytes.ofListExact L.toList L.length_toList i = L i ∧
    (FixedBytes.pairBlocks L R).toList = L.toList ++ R.toList ∧
    (bytesToBitsBE (FixedBytes.pairBlocks L R).toList).length = 8 * (w + w) ∧
    bitsToFixedBytesBE (2 * w) (bytesToBitsBE (FixedBytes.pairBlocks L R).toList) =
      FixedBytes.pairBlocks L R ∧
    bytesToBitsBE [] = [] ∧
    bytesToBitsBE (b :: xs) = byteBitsBE b ++ bytesToBitsBE xs ∧
    (byteBitsBE b).length = 8 ∧
    os2ip [b] = b.val ∧
    fixedBytesToNatLE (natToFixedBytesLE w m) = m % 2 ^ (8 * w) ∧
    (BitString.listBlock 4 (L.toList ++ R.toList) 0).length = min 4 (w + w) := by
  simp only [byte_simps, Nat.zero_mul, Nat.sub_zero, and_self, mul_add]

-- Byte and bit-list XOR involutions, self-cancellation, commutativity, associativity, and bounds.
example (a b c : Byte) (bs cs ds : List Bool) (xs ys : List Byte)
    (hxy : xs.length = ys.length) (k i : ℕ) (z : List Byte) (hblk : (i + 1) * k ≤ z.length) :
    (a ^^^ b).val = a.val ^^^ b.val ∧
    a.val < 256 ∧
    a ^^^ a = 0 ∧
    a ^^^ 0 = a ∧
    0 ^^^ a = a ∧
    a ^^^ (a ^^^ b) = b ∧
    (a ^^^ b) ^^^ b = a ∧
    ((a ^^^ b) ^^^ c = (b ^^^ a) ^^^ c) ∧
    ((a ^^^ b) ^^^ c = a ^^^ (b ^^^ c)) ∧
    List.zipWith (· ^^^ ·) xs (List.zipWith (· ^^^ ·) xs ys) = ys ∧
    List.zipWith (· ^^^ ·) (List.zipWith (· ^^^ ·) xs ys) ys = xs ∧
    List.zipWith (· ^^^ ·) xs xs = List.replicate xs.length 0 ∧
    List.zipWith (· ^^^ ·) xs ys = List.zipWith (· ^^^ ·) ys xs ∧
    List.zipWith Bool.xor bs bs = List.replicate bs.length false ∧
    List.zipWith Bool.xor bs cs = List.zipWith Bool.xor cs bs ∧
    List.zipWith Bool.xor (List.zipWith Bool.xor bs cs) ds =
      List.zipWith Bool.xor bs (List.zipWith Bool.xor cs ds) ∧
    (BitString.listBlock k z i).length ≤ k ∧
    (BitString.listBlock k z i).length = k := by
  refine ⟨by simp only [byte_simps], by grind, by simp only [byte_simps],
    by simp only [byte_simps], by simp only [byte_simps], by simp only [byte_simps],
    by simp only [byte_simps], by rw [byte_xor_comm a b], byte_xor_assoc a b c,
    by simp only [byte_simps, hxy], by simp only [byte_simps, hxy],
    by simp only [byte_simps], zipWith_byteXor_comm xs ys,
    by simp only [byte_simps], zipWith_xor_comm bs cs, zipWith_xor_assoc bs cs ds,
    length_listBlock_le k z i, length_listBlock_of_le hblk⟩

-- `grind` chaining `i2osp_length`, `os2ip_i2osp`, `os2ip_singleton`, `fixedBytesToNatLE_lt`,
-- `byte_val_lt`, `toList_pairBlocks`, and `bitsToFixedBytesBE_bytesToBitsBE`.
example {w : ℕ} (L R : FixedBytes w) (b : Byte) (bs : List Byte) (n : ℕ)
    (hi : i2osp w n = some bs) :
    bs.length = w ∧
    os2ip bs = n ∧
    os2ip [b] = b.val ∧
    fixedBytesToNatLE L < 2 ^ (8 * w) ∧
    b.val < 256 ∧
    (bytesToBitsBE (FixedBytes.pairBlocks L R).toList).length = 16 * w := by
  grind

end ByteStringSpine

/-! ### Pillar 4: `aead_simps` and `open scoped Cslib.Crypto.SymmetricCipher` -/

section AEADSpine

open scoped Cslib.Crypto.Game Cslib.Crypto.SymmetricCipher

-- Security-notion implication lattice closed automatically by `grind`:
-- (1) `INDCCA ∧ EncForge ⇒ AuthenticatedEncryption ∧ OneTimeAuthenticatedEncryption ∧ OneTimeINDCCA
--      ∧ OneTimeINDCPA ∧ OneTimeCiphertextIntegrity`
-- (2) `INDCPA ∧ SUFCMA ⇒ Encrypt-then-MAC is AE, INDCCA, 1AE, 1CCA, EncForge`.
example (E : SymmetricCipher) (hcca : E.INDCCA) (hef : E.EncForge) :
    E.AuthenticatedEncryption ∧
    E.OneTimeAuthenticatedEncryption ∧
    E.OneTimeINDCCA ∧
    E.OneTimeINDCPA ∧
    E.OneTimeCiphertextIntegrity := by
  grind

example (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (hcpa : E.INDCPA) (hmac : M.SUFCMA) :
    (encryptThenMAC E M hctLen).AuthenticatedEncryption ∧
    (encryptThenMAC E M hctLen).INDCCA ∧
    (encryptThenMAC E M hctLen).OneTimeAuthenticatedEncryption ∧
    (encryptThenMAC E M hctLen).OneTimeINDCCA ∧
    (encryptThenMAC E M hctLen).EncForge := by
  grind

-- `aead_simps` normal forms for `AuthenticatedEncryption`, `OneTimeAuthenticatedEncryption`,
-- `decryptChecked`, `blockPairValid`, `symmetricCPAReplyOn`, and `encryptThenMAC`.
example (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (n : ℕ) (ke km c tag badCt m₀ m₁ req : List Bool) (bit : Bool)
    (hbad : E.ctSpace n badCt = false)
    (hunframed : encProd encBits encBits (undelimit badCt, dropDelimited badCt) ≠ badCt)
    (hinv : blockPairValid n (undelimit req) (dropDelimited req) = false)
    (hmod : m₀.length % n = 0) (hcLen : c.length = M.msgLen n)
    (hverT : M.verify km c tag = true) (hverF : M.verify km c badCt = false) :
    (E.AuthenticatedEncryption ↔ E.INDCPA ∧ E.CiphertextIntegrity) ∧
    (E.OneTimeAuthenticatedEncryption ↔ E.OneTimeINDCPA ∧ E.OneTimeCiphertextIntegrity) ∧
    E.decryptChecked n ke badCt = none ∧
    (blockPairValid n m₀ m₁ = true ↔ m₀.length = m₁.length ∧ m₀.length % n = 0) ∧
    blockPairValid n m₀ m₀ = true ∧
    symmetricCPAReplyOn blockPairValid E.encrypt n ke bit ((), encProd encBits encBits (m₀, m₀)) =
      E.encrypt n ke m₀ ∧
    symmetricCPAReplyOn blockPairValid E.encrypt n ke bit ((), req) = pure [] ∧
    (encryptThenMAC E M hctLen).decrypt n (encProd encBits encBits (ke, km))
        (encProd encBits encBits (c, tag)) = E.decrypt n ke c ∧
    (encryptThenMAC E M hctLen).decrypt n (encProd encBits encBits (ke, km))
        (encProd encBits encBits (c, badCt)) = none ∧
    (encryptThenMAC E M hctLen).decrypt n (encProd encBits encBits (ke, km)) badCt = none ∧
    (encryptThenMAC E M hctLen).ctSpace n (encProd encBits encBits (c, tag)) = E.ctSpace n c := by
  refine ⟨by simp only [aead_simps], by simp only [aead_simps],
    by simp only [aead_simps, hbad], by simp only [aead_simps],
    by simp only [aead_simps, hmod],
    by simp only [aead_simps, hmod, ite_self, ↓reduceIte],
    by simp only [aead_simps, hinv],
    encryptThenMAC_decrypt_of_valid E M hctLen hcLen hverT,
    encryptThenMAC_decrypt_of_verify_false E M hctLen hverF,
    by simp only [aead_simps, hunframed],
    by simp only [aead_simps, hcLen, beq_self_eq_true, Bool.true_and]⟩

-- `decryptChecked_encrypt`, `CiphertextLength.le`, and `CiphertextLengthLE.mono` via `grind`.
example (E : SymmetricCipher) (n len bound : ℕ) (k msg ct : List Bool)
    (hk : k ∈ (ProbComp.eval (E.keyGen n)).support)
    (hmsg : msg.length = n)
    (hct : ct ∈ (ProbComp.eval (E.encrypt n k msg)).support)
    (hlen : E.CiphertextLength n len) (hle : len ≤ bound) :
    E.decryptChecked n k ct = some msg ∧
    E.CiphertextLengthLE n bound := by
  grind

-- Multi-step concrete AEAD advantage & forgery bound chaining over `ℝ` closed by `grind`:
-- (1) `encForgeGame` ≤ `ciGame` ≤ `encForge + CCA + Q / 2^n`,
-- (2) `encryptThenMAC` CCA advantage ≤ `CPA + 4 * qd * SUF-CMA`,
-- (3) `otpLinearHashCipher` one-time CPA = 0 and one-time CI ≤ `2^(-tagLen n)`.
example (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (ctBound tagBound Q : ℕ → ℕ) (ciAdv : CIAdversary) (ccaAdv : CCAAdversary) (n qd : ℕ)
    (hctE : E.CiphertextLengthLE n (ctBound n))
    (hctEtM : (encryptThenMAC E M hctLen).CiphertextLengthLE n (ctBound n))
    (htag : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (hqCI : (ciAdv n []).IsQueryBounded (Q n))
    (hqCCA : (ccaAdv n []).IsQueryBounded qd)
    (ε_ef ε_cca ε_cpa ε_mac : ℝ)
    (hEF : (Game.succProbability
      (ProbComp.eval (E.encForgeGame (SymmetricCipher.ciToRandEncForgeAdversary ctBound Q ciAdv)
        n)) : ℝ) ≤ ε_ef)
    (hCCA : (Game.advantage
      (ProbComp.eval (E.ccaGame (SymmetricCipher.ciToCCAAdversary ctBound Q ciAdv) false n))
      (ProbComp.eval (E.ccaGame (SymmetricCipher.ciToCCAAdversary ctBound Q ciAdv) true n)) :
        ℝ) ≤ ε_cca)
    (hCPA : (Game.advantage
      (ProbComp.eval
        (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound ccaAdv))
          false n))
      (ProbComp.eval
        (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound ccaAdv))
          true n)) : ℝ) ≤ ε_cpa)
    (hMAC : (Game.succProbability
      (ProbComp.eval
        (M.sufCmaGame
          (etmToMACForger E M tagBound
            (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => qd) ccaAdv)) n)) :
        ℝ) ≤ ε_mac) :
    (Game.succProbability (ProbComp.eval (E.encForgeGame ciAdv n)) : ℝ) ≤
      ε_ef + ε_cca + (Q n : ℝ) / (2 : ℝ) ^ n ∧
    (Game.advantage (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame ccaAdv false n))
      (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame ccaAdv true n)) : ℝ) ≤
      ε_cpa + 4 * (qd : ℝ) * ε_mac := by
  have hqd : SymmetricCipher.IsDecryptionQueryBounded (ccaAdv n []) qd := by grind
  have h1 : (Game.succProbability (ProbComp.eval (E.encForgeGame ciAdv n)) : ℝ) ≤
      ε_ef + ε_cca + (Q n : ℝ) / (2 : ℝ) ^ n := by grind
  have hmul :
      4 * (qd : ℝ) *
        (Game.succProbability
          (ProbComp.eval
            (M.sufCmaGame
              (etmToMACForger E M tagBound
                (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => qd) ccaAdv)) n)) :
            ℝ) ≤
      4 * (qd : ℝ) * ε_mac :=
    mul_le_mul_of_nonneg_left hMAC (by positivity)
  have h2 : (Game.advantage (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame ccaAdv false n))
      (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame ccaAdv true n)) : ℝ) ≤
      ε_cpa + 4 * (qd : ℝ) * ε_mac := by grind
  exact ⟨h1, h2⟩

-- With a concrete decryption query budget (`qd = 5`), `grind` closes the Encrypt-then-MAC CCA
-- bound directly without any auxiliary multiplication hint.
example (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (ctBound tagBound : ℕ → ℕ) (ccaAdv : CCAAdversary) (n : ℕ)
    (hctEtM : (encryptThenMAC E M hctLen).CiphertextLengthLE n (ctBound n))
    (htag : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (hqCCA : (ccaAdv n []).IsQueryBounded 5)
    (ε_cpa ε_mac : ℝ)
    (hCPA : (Game.advantage
      (ProbComp.eval
        (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound ccaAdv))
          false n))
      (ProbComp.eval
        (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound ccaAdv))
          true n)) : ℝ) ≤ ε_cpa)
    (hMAC : (Game.succProbability
      (ProbComp.eval
        (M.sufCmaGame
          (etmToMACForger E M tagBound
            (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => 5) ccaAdv)) n)) :
        ℝ) ≤ ε_mac) :
    (Game.advantage (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame ccaAdv false n))
      (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame ccaAdv true n)) : ℝ) ≤
      ε_cpa + 20 * ε_mac := by
  have hqd : SymmetricCipher.IsDecryptionQueryBounded (ccaAdv n []) 5 := by grind
  grind

-- Concrete `coe_succProbability_encForgeGame_encryptThenMAC_le`,
-- `coe_otpLinearHashCipher_oneTimeCI_le`, and `otpLinearHashCipher_oneTimeCPA_zero` via `grind`.
example (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (tagBound : ℕ → ℕ) (ciAdv : CIAdversary) (cpaAdv : OracleDistinguisher) (n : ℕ)
    (htag : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (tagLen : ℕ → ℕ) (htagPoly : ComputableInPolyTime tagLen encUnary encUnary)
    (ε_euf : ℝ)
    (hEUF : (Game.succProbability
      (ProbComp.eval (M.eufCmaGame (etmToMACForger E M tagBound ciAdv) n)) : ℝ) ≤ ε_euf) :
    (Game.succProbability
      (ProbComp.eval ((encryptThenMAC E M hctLen).encForgeGame ciAdv n)) : ℝ) ≤ ε_euf ∧
    Game.advantage
      (ProbComp.eval ((otpLinearHashCipher tagLen htagPoly).cpaOneTimeGame cpaAdv false n))
      (ProbComp.eval ((otpLinearHashCipher tagLen htagPoly).cpaOneTimeGame cpaAdv true n)) = 0 ∧
    (Game.succProbability
      (ProbComp.eval ((otpLinearHashCipher tagLen htagPoly).ciOneTimeGame ciAdv n)) : ℝ) ≤
      ((2 : ℝ) ^ tagLen n)⁻¹ := by
  grind

end AEADSpine

/-! ### Combined Multi-Pillar End-to-End Example -/

section CombinedExample

open scoped Cslib.Crypto.Game Cslib.Probability Cslib.OracleComp
  Cslib.RandomOracle Cslib.Crypto Cslib.Crypto.SymmetricCipher

-- Combines all four pillars in one proof:
-- 1. `ByteString` (`byte_simps`): fixed-block serialization round-trip and length check.
-- 2. `RandomOracle` (`ro_simps`): cache lookup after insert.
-- 3. `IdenticalUntilBad` + `Game` (`open scoped Cslib.Crypto.Game Cslib.OracleComp`):
--    two-hop game advantage bounded by a `CloseTo` hop plus an identical-until-bad hop.
-- 4. `AEAD` (`aead_simps` + `open scoped Cslib.Crypto.SymmetricCipher`): Encrypt-then-MAC
--    CPA advantage transfer to the underlying cipher.
example {ι σ α : Type} {spec : ι → Type} {w : ℕ}
    (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (adv : OracleDistinguisher) (n : ℕ)
    (L R : FixedBytes w) (dist : ℕ → PMF Bool) (v : Bool)
    (h₁ h₂ : (q : ι) → StateT σ PMF (spec q)) (bad : σ → Prop)
    (hiub : OracleComp.IdenticalUntilBad h₁ h₂ bad)
    (prog : OracleComp spec α) (s : σ) (next : α × σ → Game)
    (gMid : Game) (ε_mid : ℝ)
    (hMid : (Game.advantage
      (ProbComp.eval (E.cpaGame (etmToCPAAdversary M adv) false n)) gMid : ℝ) ≤ ε_mid)
    (hEq : gMid = ((OracleComp.interpret h₁ prog).run s).bind next)
    (hEnd : ProbComp.eval (E.cpaGame (etmToCPAAdversary M adv) true n) =
      ((OracleComp.interpret h₂ prog).run s).bind next) :
    bitsToFixedBytesBE (2 * w) (bytesToBitsBE (FixedBytes.pairBlocks L R).toList) =
      FixedBytes.pairBlocks L R ∧
    RandomOracle.answer dist 7 (RandomOracle.ofList [(7, v)]) =
      PMF.pure (v, RandomOracle.ofList [(7, v)]) ∧
    (Game.advantage
      (ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv false n))
      (ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv true n)) : ℝ) ≤
      ε_mid + Pr[(OracleComp.interpret h₁ prog).run s, {x | bad x.2}] := by
  have hbyte :
      bitsToFixedBytesBE (2 * w) (bytesToBitsBE (FixedBytes.pairBlocks L R).toList) =
        FixedBytes.pairBlocks L R := by
    simp only [byte_simps]
  have hro :
      RandomOracle.answer dist 7 (RandomOracle.ofList [(7, v)]) =
        PMF.pure (v, RandomOracle.ofList [(7, v)]) := by
    simp only [ro_simps]
  have hetm :
      (Game.advantage
        (ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv false n))
        (ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv true n)) : ℝ) =
      Game.advantage
        (ProbComp.eval (E.cpaGame (etmToCPAAdversary M adv) false n))
        (ProbComp.eval (E.cpaGame (etmToCPAAdversary M adv) true n)) := by
    simp only [aead_simps]
  have hiubHop :
      (Game.advantage
        (((OracleComp.interpret h₁ prog).run s).bind next)
        (((OracleComp.interpret h₂ prog).run s).bind next) : ℝ) ≤
      Pr[(OracleComp.interpret h₁ prog).run s, {x | bad x.2}] := by
    have hclose := hiub.closeTo_bind prog s next
    have hfin : ((OracleComp.interpret h₁ prog).run s).toOuterMeasure {x | bad x.2} ≠ ⊤ :=
      ne_of_lt ((PMF.toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top)
    grind
  have hbound :
      (Game.advantage
        (ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv false n))
        (ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv true n)) : ℝ) ≤
      ε_mid + Pr[(OracleComp.interpret h₁ prog).run s, {x | bad x.2}] := by
    grind
  exact ⟨hbyte, hro, hbound⟩

end CombinedExample

end CslibFrontierTests.Crypto.AutomationSpine
