/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.AEADAutomation
import CslibFrontier.Crypto.Game.Automation -- shake: keep
import CslibFrontier.Crypto.Primitives.ByteString.Automation
import CslibFrontier.Languages.Probabilistic.Automation
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep

/-!
# Crypto Automation Spine Regression Tests

Focused multi-step tactic regression tests exercising the four automation pillars (`game_norm`,
`ro_simps`, `byte_simps`, `aead_simps`) and their `scoped grind` / `scoped grind_pattern` theories
on multi-hop game chains, until-bad difference hops, random-oracle/permutation cache queries,
byte-string endian/block/XOR confluence, authenticated-encryption lattices and concrete bounds, and
a combined cross-pillar multi-hop proof.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AutomationSpine

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Pillar 1: `game_norm` and `open scoped Cslib.Crypto.Game` -/

section GameSpine

open scoped Cslib.Crypto.Game

-- Multi-step normal-form reduction combining `advantage_self`, `advantage_not`, `pure` games,
-- complementation, and `NNReal.coe_{zero,one}` via `simp only [game_norm]`.
example (g : Game) :
    Game.advantage (g.map Bool.not) (PMF.pure false) + Game.failProbability (g.map Bool.not) = 1 ∧
    Game.advantage (PMF.pure true) (g.map Bool.not) + Game.failProbability g = 1 ∧
    (Game.advantage g g : ℝ) = 0 ∧
    (Game.succProbability (PMF.pure true) : ℝ) = 1 ∧
    (Game.failProbability (PMF.pure false) : ℝ) = 1 := by
  simp only [game_norm, and_self]

-- Four-game multi-hop chain in `ℝ` combining symmetry, triangle inequality, `Bool.not`,
-- `[0, 1]` bounds, and signed difference bound closed directly by `grind`.
example (g₀ g₁ g₂ g₃ : Game) (ε₁ ε₂ ε₃ : ℝ)
    (h₁ : (Game.advantage g₁ g₀ : ℝ) ≤ ε₁)
    (h₂ : (Game.advantage g₁ g₂ : ℝ) ≤ ε₂)
    (h₃ : (Game.advantage (g₃.map Bool.not) (g₂.map Bool.not) : ℝ) ≤ ε₃) :
    (Game.advantage g₀ g₃ : ℝ) ≤ ε₁ + ε₂ + ε₃ ∧
    (0 : ℝ) ≤ Game.advantage g₀ g₃ ∧
    (Game.advantage g₀ g₃ : ℝ) ≤ 1 ∧
    (Game.succProbability g₀ : ℝ) - Game.succProbability g₃ ≤ ε₁ + ε₂ + ε₃ := by
  grind

-- Multi-hop `CloseTo` symmetry, target-gated `trans_le`, and `of_one_le` closed without
-- E-graph divergence.
example {α : Type} (μ₀ μ₁ μ₂ μ₃ : PMF α) (ε₁ ε₂ : ℝ≥0∞) (δ : ℝ≥0)
    (h₁ : CloseTo μ₁ μ₀ ε₁) (h₂ : CloseTo μ₁ μ₂ ε₂) (h₃ : μ₂ = μ₃)
    (hle : ε₁ + ε₂ ≤ δ) (hbig : (1 : ℝ≥0∞) ≤ ε₁ + 1) :
    CloseTo μ₀ μ₃ δ ∧
    CloseTo μ₃ μ₀ (ε₁ + 1) := by
  grind

-- Downstream `CloseTo` symmetry, `CloseTo.bind_left`, and `advantage_bind_le_of_closeTo` closed
-- in one `grind` call.
example {α : Type} (μ₀ μ₁ : PMF α) (δ : ℝ≥0) (test : α → Game) (h : CloseTo μ₁ μ₀ δ) :
    CloseTo (μ₀.bind test) (μ₁.bind test) δ ∧
    Game.advantage (μ₀.bind test) (μ₁.bind test) ≤ δ ∧
    Game.advantage (μ₁.bind test) (μ₀.bind test) ≤ δ := by
  grind

-- Multi-hop `IndistinguishableWithError` symmetry and target-gated `trans_le` closed by `grind`.
example {Adv : Type*} (g₀ g₁ g₂ : Adv → ℕ → Game) (Adm : Adv → Prop)
    (ε₁ ε₂ : ℕ → ℝ≥0)
    (h01 : Game.IndistinguishableWithError g₁ g₀ Adm ε₁)
    (h12 : Game.IndistinguishableWithError g₁ g₂ Adm ε₂) :
    Game.IndistinguishableWithError g₀ g₂ Adm (fun n => ε₁ n + ε₂ n) ∧
    Game.IndistinguishableWithError g₂ g₀ Adm (fun n => ε₁ n + ε₂ n) := by
  grind

-- `IndistinguishableWithError` + `Negligible.add` + symmetry into `Game.Indistinguishable` closed
-- in one `grind` call.
example {Adv : Type*} (g₀ g₂ : Adv → ℕ → Game) (Adm : Adv → Prop)
    (ε₁ ε₂ : ℕ → ℝ≥0)
    (h02 : Game.IndistinguishableWithError g₀ g₂ Adm (fun n => ε₁ n + ε₂ n))
    (hε₁ : Negligible ε₁) (hε₂ : Negligible ε₂) :
    Game.Indistinguishable g₀ g₂ Adm ∧
    Game.Indistinguishable g₂ g₀ Adm := by
  grind

end GameSpine

/-! ### Pillar 2: `ro_simps` and Probabilistic / Until-Bad / RO / RP `scoped grind` -/

section ProbabilisticSpine

open scoped Cslib.Probability Cslib.OracleComp Cslib.ProbOracleComp
  Cslib.RandomOracle Cslib.RandomPermutation

-- Multi-step `Pr[·]` monad-law and event-probability normalization via `simp only [ro_simps]`.
example (p : ProbComp Bool) (q : ProbComp ℕ) (g : ℕ → ProbComp ℕ) (f : ℕ → ProbComp Bool)
    (b : Bool) :
    Pr[((pure 3 : ProbComp ℕ) >>= f) >>= pure] = Pr[f 3] ∧
    Pr[(q >>= g) >>= f] = Pr[q >>= fun n => g n >>= f] ∧
    Pr[(pure true : ProbComp Bool)] - Pr[(PMF.pure false : PMF Bool)] = 1 ∧
    Pr[PMF.pure b, (Set.univ : Set Bool)] - Pr[PMF.pure b, (∅ : Set Bool)] = 1 ∧
    Pr[p >>= pure] = Pr[p] := by
  simp only [ro_simps, sub_zero, and_self]

-- Event monotonicity, `[0, 1]` bounds, and complement sum closed directly by `grind`.
example {α : Type*} (μ : PMF α) (s t : Set α) (hst : s ⊆ t) :
    0 ≤ Pr[μ, s] ∧ Pr[μ, s] ≤ Pr[μ, t] ∧ Pr[μ, t] ≤ 1 ∧ Pr[μ, tᶜ] ≤ Pr[μ, sᶜ] := by
  grind

-- Two-sided `OracleComp.IdenticalUntilBad` and `ProbOracleComp.IdenticalUntilBad` difference hops
-- closed directly by `grind` without manual `have` workarounds.
example {ι σ α : Type} {spec : ι → Type}
    (h₁ h₂ : (q : ι) → StateT σ PMF (spec q)) (bad : σ → Prop)
    (hiub : OracleComp.IdenticalUntilBad h₁ h₂ bad)
    (prog : OracleComp spec α) (s : σ) (next : α × σ → PMF Bool) (B : ℝ)
    (hB : Pr[(OracleComp.interpret h₂ prog).run s, {x | bad x.2}] ≤ B) :
    |(((OracleComp.interpret h₁ prog).run s).bind next true).toReal -
      (((OracleComp.interpret h₂ prog).run s).bind next true).toReal| ≤ B := by
  grind

example {Query State α : Type} {spec : Query → Type}
    (h₁ h₂ : (q : Query) → StateT State PMF (spec q)) (bad : State → Prop)
    (hiub : ProbOracleComp.IdenticalUntilBad h₁ h₂ bad)
    (prog : ProbOracleComp spec α) (s : State) (next : α × State → PMF Bool) (B : ℝ)
    (hB : Pr[ProbOracleComp.runWith h₂ prog s, {x | bad x.2}] ≤ B) :
    |((ProbOracleComp.runWith h₁ prog s).bind next true).toReal -
      ((ProbOracleComp.runWith h₂ prog s).bind next true).toReal| ≤ B := by
  grind

-- Chained `RandomOracle` cache insert/lookup/memoize normalization via `simp only [ro_simps]`
-- and query-bounded cache-length arithmetic via `grind`.
example (dist : ℕ → PMF Bool) (cache lcache lcache' : List (ℕ × Bool)) (v₁ v₂ res : Bool)
    (prog : OracleComp (fun _ : ℕ => Bool) Bool) (calls : ℕ)
    (hcalls : prog.IsQueryBounded calls)
    (hmem : (res, lcache') ∈
      ((OracleComp.interpret (Cslib.memoize dist) prog).run lcache).support) :
    RandomOracle.ofList ((1, v₁) :: (2, v₂) :: cache) 2 = some v₂ ∧
    RandomOracle.answer dist 1 (RandomOracle.ofList ((1, v₁) :: cache)) =
      PMF.pure (v₁, RandomOracle.ofList ((1, v₁) :: cache)) ∧
    RandomOracle.answer dist 4 (Function.update (RandomOracle.ofList cache) 4 (some v₁)) =
      PMF.pure (v₁, Function.update (RandomOracle.ofList cache) 4 (some v₁)) ∧
    Cslib.memoize dist 1 ((1, v₁) :: cache) = PMF.pure (v₁, (1, v₁) :: cache) ∧
    Cslib.memoize dist 1 [] = ((dist 1).bind fun v => PMF.pure (v, [(1, v)])) ∧
    lcache'.length ≤ lcache.length + calls := by
  refine ⟨by simp only [ro_simps, show (2 : ℕ) ≠ 1 by decide], by simp only [ro_simps],
    by simp only [ro_simps], by simp only [ro_simps, pmf_norm], by simp only [ro_simps, pmf_norm],
    by grind⟩

-- Chained `RandomPermutation` forward/inverse cancellation, bidirectional lookup, and cardinality /
-- cache-growth bounds closed by `simp only [ro_simps]` and `grind`.
example {α : Type} [DecidableEq α] [Fintype α] [Nonempty α]
    (π : Equiv.Perm α) (x₁ x₂ y₁ y₂ : α) (cache : RandomPermutation.Cache α)
    (q : RandomPermutation.PermQuery α) (r₁ r₂ : α × RandomPermutation.Cache α)
    (h₁ : r₁ ∈ (RandomPermutation.answer q cache).support)
    (h₂ : r₂ ∈ (RandomPermutation.forgetfulAnswer q cache).support)
    (hneq : y₂ ≠ y₁) :
    RandomPermutation.evalPerm π (.forward (RandomPermutation.evalPerm π (.inverse y₁))) = y₁ ∧
    (RandomPermutation.evalPerm π (.forward x₁) = RandomPermutation.evalPerm π (.forward x₂) ↔
      x₁ = x₂) ∧
    RandomPermutation.invLookup [(x₁, y₁)] y₂ = none ∧
    RandomPermutation.freshAnswers ([] : RandomPermutation.Cache α) q = Finset.univ ∧
    Fintype.card α - cache.length ≤ (RandomPermutation.freshAnswers cache q).card ∧
    (RandomPermutation.freshAnswers cache q).card ≤ Fintype.card α ∧
    r₁.2.length + r₂.2.length ≤ 2 * cache.length + 2 := by
  refine ⟨by simp only [ro_simps], by simp only [ro_simps], by simp only [ro_simps, hneq],
    by simp only [ro_simps], by grind, by grind, by grind⟩

end ProbabilisticSpine

/-! ### Pillar 3: `byte_simps` and `open scoped Cslib.Crypto` -/

section ByteStringSpine

open Cslib.BitString
open scoped Cslib.Crypto

-- Confluence of `FixedBytes.pairBlocks`, `bytesToBitsBE`, `bitsToFixedBytesBE`, endian round-trips
-- (`Nat.mod_eq_of_lt` with `hn`, `BitString.ofFn_ofList` with `hu`), and `listBlock` under
-- `simp only [byte_simps]`.
example {w k m n : ℕ} (L R : FixedBytes w) (b : Byte) (hk : List Bool) (u : List Bool)
    (hn : n < 2 ^ (8 * k)) (hu : u.length = m) :
    bitsToFixedBytesBE (2 * w) (bytesToBitsBE (FixedBytes.pairBlocks L R).toList) =
      FixedBytes.pairBlocks L R ∧
    (bytesToBitsBE (FixedBytes.pairBlocks L R).toList).length = 8 * (w + w) ∧
    os2ip [b] = b.val ∧
    fixedBytesToNatLE (natToFixedBytesLE k n) = n ∧
    BitString.listXor m [hk, BitString.listXor m [hk, u]] = u ∧
    (BitString.listBlock 4 (L.toList ++ R.toList) 0).length = min 4 (w + w) := by
  refine ⟨by simp only [byte_simps], by simp only [byte_simps, mul_add], by simp only [byte_simps],
    by simp only [byte_simps, hn], by simp only [byte_simps, hu],
    by simp only [byte_simps, Nat.zero_mul, Nat.sub_zero]⟩

-- Multi-step byte and bit-list XOR involutions and `grind` chaining `i2osp`/`os2ip`/`pairBlocks`.
example {w : ℕ} (L R : FixedBytes w) (a b : Byte) (xs ys : List Byte) (bs : List Bool)
    (n : ℕ) (hxy : xs.length = ys.length) (hi : i2osp w n = some xs) :
    (a ^^^ (a ^^^ b)) ^^^ 0 = b ∧
    List.zipWith (· ^^^ ·) xs (List.zipWith (· ^^^ ·) xs ys) = ys ∧
    List.zipWith (· ^^^ ·) (List.zipWith (· ^^^ ·) xs ys) ys = xs ∧
    List.zipWith (· ^^^ ·) xs xs = List.replicate w 0 ∧
    List.zipWith Bool.xor bs bs = List.replicate bs.length false ∧
    os2ip xs = n ∧
    fixedBytesToNatLE L < 2 ^ (8 * w) ∧
    a.val < 256 ∧
    (bytesToBitsBE (FixedBytes.pairBlocks L R).toList).length = 16 * w := by
  refine ⟨by simp only [byte_simps], by simp only [byte_simps, hxy], by simp only [byte_simps, hxy],
    by grind, by simp only [byte_simps], by grind, by grind, by grind, by grind⟩

end ByteStringSpine

/-! ### Pillar 4: `aead_simps` and `open scoped Cslib.Crypto.SymmetricCipher` -/

section AEADSpine

open scoped Cslib.Crypto.Game Cslib.Crypto.SymmetricCipher

-- Multi-step AEAD security implication lattices closed in one `grind` call.
example (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (hcca : E.INDCCA) (hef : E.EncForge) (hmac : M.SUFCMA) :
    E.AuthenticatedEncryption ∧
    E.OneTimeAuthenticatedEncryption ∧
    E.OneTimeINDCCA ∧
    E.OneTimeINDCPA ∧
    (encryptThenMAC E M hctLen).INDCCA ∧
    (encryptThenMAC E M hctLen).OneTimeAuthenticatedEncryption ∧
    (encryptThenMAC E M hctLen).EncForge := by
  grind

-- Framed `symmetricCPAReplyOn` and `encryptThenMAC` decryption/rejection via `aead_simps`.
example (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (n : ℕ) (ke km c tag badCt m₀ req : List Bool) (bit : Bool)
    (hbad : E.ctSpace n badCt = false)
    (hunframed : encProd encBits encBits (undelimit badCt, dropDelimited badCt) ≠ badCt)
    (hinv : blockPairValid n (undelimit req) (dropDelimited req) = false)
    (hmod : m₀.length % n = 0) (hcLen : c.length = M.msgLen n)
    (hverT : M.verify km c tag = true) (hverF : M.verify km c badCt = false) :
    E.decryptChecked n ke badCt = none ∧
    symmetricCPAReplyOn blockPairValid E.encrypt n ke bit ((), encProd encBits encBits (m₀, m₀)) =
      E.encrypt n ke m₀ ∧
    symmetricCPAReplyOn blockPairValid E.encrypt n ke bit ((), req) = pure [] ∧
    (encryptThenMAC E M hctLen).decrypt n (encProd encBits encBits (ke, km))
        (encProd encBits encBits (c, tag)) = E.decrypt n ke c ∧
    (encryptThenMAC E M hctLen).decrypt n (encProd encBits encBits (ke, km))
        (encProd encBits encBits (c, badCt)) = none ∧
    (encryptThenMAC E M hctLen).decrypt n (encProd encBits encBits (ke, km)) badCt = none ∧
    (encryptThenMAC E M hctLen).ctSpace n (encProd encBits encBits (c, tag)) = E.ctSpace n c := by
  refine ⟨by simp only [aead_simps, hbad], by simp only [aead_simps, hmod, ite_self, ↓reduceIte],
    by simp only [aead_simps, hinv],
    by simp only [aead_simps, hcLen, beq_self_eq_true, hverT, Bool.and_self, ↓reduceIte],
    by simp only [aead_simps, hverF, Bool.and_false, Bool.false_eq_true, ↓reduceIte],
    by simp only [aead_simps, hunframed],
    by simp only [aead_simps, hcLen, beq_self_eq_true, Bool.true_and]⟩

-- Multi-step concrete AEAD bounds over `ℝ`:
-- (1) `encForgeGame` ≤ `ciGame` ≤ `encForge + CCA + Q / 2^n`,
-- (2) `encryptThenMAC` CCA advantage for `qd = 5` closed directly from `IsQueryBounded 5`
--     without any manual `have hqd`,
-- (3) `decryptChecked_encrypt` + `CiphertextLength` monotonicity.
example (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (ctBound tagBound Q : ℕ → ℕ) (ciAdv : CIAdversary) (ccaAdv : CCAAdversary)
    (n len bound : ℕ) (k msg ct : List Bool)
    (hk : k ∈ (ProbComp.eval (E.keyGen n)).support) (hmsg : msg.length = n)
    (hct : ct ∈ (ProbComp.eval (E.encrypt n k msg)).support)
    (hlen : E.CiphertextLength n len) (hle : len ≤ bound)
    (hctE : E.CiphertextLengthLE n (ctBound n))
    (hctEtM : (encryptThenMAC E M hctLen).CiphertextLengthLE n (ctBound n))
    (htag : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (hqCI : (ciAdv n []).IsQueryBounded (Q n))
    (hqCCA : (ccaAdv n []).IsQueryBounded 5)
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
            (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => 5) ccaAdv)) n)) :
        ℝ) ≤ ε_mac) :
    E.decryptChecked n k ct = some msg ∧
    E.CiphertextLengthLE n bound ∧
    (Game.succProbability (ProbComp.eval (E.encForgeGame ciAdv n)) : ℝ) ≤
      ε_ef + ε_cca + (Q n : ℝ) / (2 : ℝ) ^ n ∧
    (Game.advantage (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame ccaAdv false n))
      (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame ccaAdv true n)) : ℝ) ≤
      ε_cpa + 20 * ε_mac := by
  grind

end AEADSpine

/-! ### Combined Multi-Pillar End-to-End Example -/

section CombinedExample

open scoped Cslib.Crypto.Game Cslib.Probability Cslib.OracleComp
  Cslib.RandomOracle Cslib.Crypto Cslib.Crypto.SymmetricCipher

-- Combines all four pillars in one proof (`ByteString` + `RandomOracle` + `IdenticalUntilBad` +
-- `Game` + `EncryptThenMAC`), closing the until-bad + triangle-inequality + EtM CPA transfer in
-- `grind` without manual `have hclose` or `have hfin` boilerplate.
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
  refine ⟨by simp only [byte_simps], by simp only [ro_simps], ?_⟩
  simp only [aead_simps]
  grind

end CombinedExample

end CslibFrontierTests.Crypto.AutomationSpine
