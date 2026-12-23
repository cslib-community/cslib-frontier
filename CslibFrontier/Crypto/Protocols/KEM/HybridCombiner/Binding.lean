/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Frameworks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# CFRG Hybrid KEM Binding Security and Cross-Instantiation Domain Separation

Formalizes KEM binding (`LEAK-BIND-K-PK`, `LEAK-BIND-K-CT`), the expanded-key vs. shared-seed
model split, and cross-instantiation domain separation ([ConnollyBarnesGrubbs2026], `7f5e2c605c22`,
PR `#130` `f66e61012992`, §§6.1.4, 6.2.2, 6.4.2, 6.5.1):
* **Expanded-key (standard model)**: UG reduces to `CollisionResistant H` via
  `encodeUniversalBytes_injective`; CG/CK reduce to `CollisionResistant H` + PQ binding via
  `encodeC2PRIBytes_injective`.
* **Shared-seed model split (PR `#130`, §6.4.2)**: UG holds in the **standard model** under
  `CollisionResistant H` alone for any fixed polytime `prg`; CG/CK model `PRG` as a programmable
  random oracle (`prgRandomOracle`), reducing to `CollisionResistant H`, seed-keyed PQ binding
  (`ByteKEMFamily.IsSeedKeyed`), and RO terms `Q₁ n / 2^(8 * seedLen n)` and
  `2 * Q₁ n / 2^(8 * seedLen n)`.
* **Cross-instantiation domain separation (§6.5.1)**: lifts `Cslib.Language.IsSuffixFree` and
  `concreteHybridLabels_isSuffixFree` to multi-instance binding under `CollisionResistant H`.

## Main definitions
* `ByteKEMFamily`, `ByteNominalGroupFamily`, `ByteKEMFamily.IsSeedKeyed`, `leakBindKPKGame`,
  `leakBindKCTGame`, `ByteKEMFamily.LeakBindKPK`, `ByteKEMFamily.LeakBindKCT`,
  `keyedLeakBindKPKGame`, `keyedLeakBindKCTGame`, `sharedSeedPRGROMLeakBindKCTGame`,
  `sharedSeedPRGROMLeakBindKPKGame`, `crossInstanceBindGame`

## Main theorems
* `ugExpanded_leakBindKPK_of_collisionResistant`, `ugExpanded_leakBindKCT_of_collisionResistant`,
  `cgExpanded_leakBindKPK`, `cgExpanded_leakBindKCT`, `ckExpanded_leakBindKPK`,
  `ckExpanded_leakBindKCT`, `ugSharedSeed_leakBindKPK_of_collisionResistant`,
  `ugSharedSeed_leakBindKCT_of_collisionResistant`,
  `succProbability_sharedSeedPRGROMLeakBindKCTGame_le`,
  `succProbability_sharedSeedPRGROMLeakBindKPKGame_le`, `cgSharedSeed_prgROM_leakBindKCT`,
  `cgSharedSeed_prgROM_leakBindKPK`, `ckSharedSeed_prgROM_leakBindKCT`,
  `ckSharedSeed_prgROM_leakBindKPK`, `crossInstanceBind_of_collisionResistant`,
  `concreteHybridLabels_crossInstanceBind_of_cr`, `not_leakBindKPK_constKey`,
  `not_leakBindKCT_constKey`

## References
* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid Key Encapsulation Mechanisms*
  (`draft-irtf-cfrg-hybrid-kems`)][ConnollyBarnesGrubbs2026], §§6.1.4, 6.2.2, 6.4.2, 6.5.1.
* [D. Connolly, R. Barnes, *Concrete Hybrid Key Encapsulation Mechanisms*
  (`draft-irtf-cfrg-concrete-hybrid-kems`)][ConnollyBarnes2026], §§3.2.1, 4, 6.
-/

@[expose] public section
namespace Cslib.Crypto.Protocols.KEM.HybridCombiner
open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal ENNReal
/-! ### Section 1: Encodings, Uniform Byte Sampling, Families, and Binding Games -/
/-- Byte-serialized expanded `HybridSecretKey`. -/
abbrev ByteHybridSK := HybridSecretKey (List Byte) (List Byte) (List Byte) (List Byte)
/-- Byte-level binding ciphertext-pair claim. -/
abbrev ByteBindClaim := BindKCTClaim (List Byte)
/-- Lazy random-oracle memoization cache over bit strings. -/
abbrev ROCache := List (List Bool × List Bool)
/-- Framed encoding of an optional byte string. -/
abbrev encOptBytes := encSilentOption encByteList
/-- Framed encoding of an optional byte-string pair. -/
abbrev encOptBytePair := encSilentOption (encProd encByteList encByteList)
/-- Framed encoding of `(1^n, bs)`. -/
abbrev encUnaryBytes := encProd encUnary encByteList
/-- Framed encoding of `(1^n, a, b)`. -/
abbrev encCallArg {A B : Type} (eA : A ↪ List Bool) (eB : B ↪ List Bool) :=
  encProd encUnary (encProd eA eB)
private abbrev encROCache := encMemoCache encBits encBits
private abbrev PolyDec {S} (e : S ↪ List Bool) (d : ℕ → S → List Byte → Option (List Byte)) :=
  ComputableInPolyTime (fun p : ℕ × S × List Byte => d p.1 p.2.1 p.2.2)
    (encCallArg e encByteList) encOptBytes
/-- Framed encoding of `ByteBindClaim`. -/
enc_structure encBindClaim : BindKCTClaim (List Byte) where ct₁ : encByteList, ct₂ : encByteList
/-- Framed encoding of `ByteHybridSK`. -/
enc_structure encHybridSK : HybridSecretKey (List Byte) (List Byte) (List Byte) (List Byte) where
  skPQ : encByteList, skTrad : encByteList, pkPQ : encByteList, pkTrad : encByteList
/-- Input `(1^n, ek₁, dk₁, ek₂, dk₂)` to a `LEAK-BIND-K-PK` adversary. -/
structure LeakBindKPKInput (SK : Type) where
  /-- Security parameter. -/ secParam : ℕ
  /-- First public key. -/ ek₁ : List Byte
  /-- First secret key. -/ dk₁ : SK
  /-- Second public key. -/ ek₂ : List Byte
  /-- Second secret key. -/ dk₂ : SK
/-- Framed encoding of `LeakBindKPKInput SK`. -/
enc_structure encKPKIn (SK : Type) (encSK : SK ↪ List Bool) : LeakBindKPKInput SK where
  secParam : encUnary, ek₁ : encByteList, dk₁ : encSK, ek₂ : encByteList, dk₂ : encSK
/-- Input `(1^n, ek, dk)` to a `LEAK-BIND-K-CT` adversary. -/
structure LeakBindKCTInput (SK : Type) where
  /-- Security parameter. -/ secParam : ℕ
  /-- Public key. -/ ek : List Byte
  /-- Secret key. -/ dk : SK
/-- Framed encoding of `LeakBindKCTInput SK`. -/
enc_structure encKCTIn (SK : Type) (encSK : SK ↪ List Bool) : LeakBindKCTInput SK where
  secParam : encUnary, ek : encByteList, dk : encSK
/-- Framed encoding of a cross-instantiation binding claim `(sk₁, ct₁, sk₂, ct₂)`. -/
abbrev encCrossClaim {SK₁ SK₂ : Type} (e₁ : SK₁ ↪ List Bool) (e₂ : SK₂ ↪ List Bool) :=
  encProd e₁ (encProd encByteList (encProd e₂ encByteList))
/-- Keyed `LEAK-BIND-K-PK` adversary. -/
abbrev KeyedKPKAdv (SK : Type) := List Bool × LeakBindKPKInput SK → ProbComp ByteBindClaim
/-- Keyed `LEAK-BIND-K-CT` adversary. -/
abbrev KeyedKCTAdv (SK : Type) := List Bool × LeakBindKCTInput SK → ProbComp ByteBindClaim
/-- Framed encoding of a keyed `LEAK-BIND-K-PK` adversary input. -/
abbrev encKeyedKPKIn {SK : Type} (encSK : SK ↪ List Bool) := encProd encBits (encKPKIn SK encSK)
/-- Framed encoding of a keyed `LEAK-BIND-K-CT` adversary input. -/
abbrev encKeyedKCTIn {SK : Type} (encSK : SK ↪ List Bool) := encProd encBits (encKCTIn SK encSK)
private abbrev KCTArg (SK : Type) := ℕ × LeakBindKCTInput SK × ByteBindClaim
private abbrev KPKArg (SK : Type) := ℕ × LeakBindKPKInput SK × ByteBindClaim
private theorem poly_optBind {α β γ : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {eC : γ ↪ List Bool} {v : α → Option β} {f : α → β → Option γ}
    (hv : ComputableInPolyTime v eA (encSilentOption eB))
    (hf : ComputableInPolyTime (fun p : α × β => f p.1 p.2) (encProd eA eB) (encSilentOption eC)) :
    ComputableInPolyTime (fun a => (v a).bind (f a)) eA (encSilentOption eC) := by
  convert hv.optionElimWithInput (body := f) (.const none) hf using 1
  exact funext fun a => by cases v a <;> rfl
private theorem poly_splitBytes {α : Type} {eA : α ↪ List Bool} {a b : α → ℕ} {bs : α → List Byte}
    (ha : ComputableInPolyTime a eA encUnary) (hb : ComputableInPolyTime b eA encUnary)
    (hbs : ComputableInPolyTime bs eA encByteList) :
    ComputableInPolyTime (fun x => splitBytes (a x) (b x) (bs x)) eA encOptBytePair := by
  rw [show (fun x => splitBytes (a x) (b x) (bs x)) = fun x =>
      if (bs x).length = a x + b x then some ((bs x).take (a x), (bs x).drop (a x)) else none from
    funext fun x => by simp [splitBytes]]
  exact .ite_decide (.decide_eq' (.byteList_length' hbs) (by polytime))
    ((ComputableInPolyTime.optionSome _).comp ((ComputableInPolyTime.byteList_take' hbs ha).prod
      (ComputableInPolyTime.byteList_drop' hbs ha))) (.const none)
/-- Sample a uniform `m`-byte string by decoding `8 * m` fair bits via `Decoder.byteList`. -/
noncomputable def sampleBytes (m : ℕ) : ProbComp (List Byte) :=
  Decoder.byteList.decode <$> BitString.sampleList (8 * m)
private theorem length_of_mem_support_sampleBytes {m : ℕ} {bs : List Byte}
    (h : bs ∈ (ProbComp.eval (sampleBytes m)).support) : bs.length = m := by
  supp_cases h [sampleBytes, BitString.eval_sampleList] with ⟨w, hw, rfl⟩
  have hlen := BitString.length_of_mem_support_uniformList hw
  simp only [Decoder.byteList, FixedBytes.length_toList, hlen]
  omega
private theorem map_encByteList_sampleBytes (m : ℕ) :
    (ProbComp.eval (sampleBytes m)).map encByteList = BitString.uniformList (8 * m) := by
  simp only [sampleBytes, ProbComp.eval_map, BitString.eval_sampleList, PMF.map_comp]
  refine (PMF.bind_congr_on_support _ _ _ fun w hw => ?_).trans (PMF.map_id _)
  simp only [Function.comp_def, id_eq, ← (decByteList_eq_some_iff w (Decoder.byteList.decode w)).mp
    (by simp [decByteList, BitString.length_of_mem_support_uniformList hw])]
/-- Uniform strict-PPT certificate for `sampleBytes`. -/
@[fun_prop, program_certificate] theorem isPPTOn_sampleBytes :
    IsPPTOn encUnary encByteList sampleBytes := by
  have _ := Decoder.byteList.computableInPolyTime
  realize_ppt [sampleBytes]
/-- Byte-serialized `ComponentKEM` family ([ConnollyBarnesGrubbs2026], §4.1). -/
structure ByteKEMFamily where
  /-- Component KEM. -/
  kem : ℕ → ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)
  /-- Byte sizes. -/ sizes : ℕ → ComponentKEM.ByteSizes
namespace ByteKEMFamily
/-- Every parameter `n` satisfies `ComponentKEM.ByteWellFormed`. -/
def WellFormed (F : ByteKEMFamily) : Prop := ∀ n, (F.kem n).ByteWellFormed (F.sizes n)
/-- Decapsulation outputs satisfy fixed `nCT` and `nSS` byte lengths. -/
def DecapsWellFormed (F : ByteKEMFamily) : Prop := ∀ n sk ct ss,
  (F.kem n).decaps sk ct = some ss → ct.length = (F.sizes n).nCT ∧ ss.length = (F.sizes n).nSS
/-- Uniform strict polynomial-time efficiency for a `ByteKEMFamily`. -/
structure Efficient (F : ByteKEMFamily) : Prop where
  /-- Seed len. -/ nSeed_poly : ComputableInPolyTime (fun n => (F.sizes n).nSeed) encUnary encUnary
  /-- CT len. -/ nCT_poly : ComputableInPolyTime (fun n => (F.sizes n).nCT) encUnary encUnary
  /-- Keygen. -/
  generateKeyPair_ppt : IsPPTOn encUnary encOptBytePair (fun n => (F.kem n).generateKeyPair)
  /-- Derive. -/ deriveKeyPair_poly :
    ComputableInPolyTime (fun ⟨n, s⟩ => (F.kem n).deriveKeyPair s) encUnaryBytes encOptBytePair
  /-- Decaps. -/ decaps_poly : ComputableInPolyTime
    (fun ⟨n, sk, ct⟩ => (F.kem n).decaps sk ct) (encCallArg encByteList encByteList) encOptBytes
/-- Seed-keyed law (`Ndk = Nseed`, [ConnollyBarnes2026], §3.2.1): `generateKeyPair` samples a
uniform `nSeed`-byte seed as `dk`, and decapsulation under derived `dk` agrees with the seed. -/
def IsSeedKeyed (F : ByteKEMFamily) : Prop :=
  (∀ n, ProbComp.eval (F.kem n).generateKeyPair =
    (ProbComp.eval (sampleBytes (F.sizes n).nSeed)).bind fun s =>
      PMF.pure (((F.kem n).deriveKeyPair s).map fun p => (p.1, s))) ∧
  (∀ n s ek dk ct, (F.kem n).deriveKeyPair s = some (ek, dk) →
    (F.kem n).decaps dk ct = (F.kem n).decaps s ct)
end ByteKEMFamily
/-- Byte-serialized `NominalGroup` family ([ConnollyBarnesGrubbs2026], §4.2). -/
structure ByteNominalGroupFamily where
  /-- Decoded element type. -/ Elem : ℕ → Type
  /-- Nominal group. -/
  group : (n : ℕ) → NominalGroup (Elem n) (List Byte) (List Byte) (List Byte) (List Byte)
  /-- Fixed byte sizes. -/ sizes : ℕ → NominalGroup.Sizes
namespace ByteNominalGroupFamily
/-- Every parameter `n` satisfies `NominalGroup.ByteWellFormed`. -/
def WellFormed (G : ByteNominalGroupFamily) : Prop := ∀ n, (G.group n).ByteWellFormed (G.sizes n)
/-- Uniform strict polynomial-time efficiency for a `ByteNominalGroupFamily`. -/
structure Efficient (G : ByteNominalGroupFamily) : Prop where
  /-- Seed len. -/ nSeed_poly : ComputableInPolyTime (fun n => (G.sizes n).nSeed) encUnary encUnary
  /-- Elem len. -/ nElem_poly : ComputableInPolyTime (fun n => (G.sizes n).nElem) encUnary encUnary
  /-- Scalar. -/ sampleScalar_ppt : IsPPTOn encUnary encByteList (fun n => (G.group n).sampleScalar)
  /-- PK. -/ publicKey_poly :
    ComputableInPolyTime (fun ⟨n, sk⟩ => (G.group n).publicKey sk) encUnaryBytes encByteList
  /-- Random scalar. -/ randomScalar_poly :
    ComputableInPolyTime (fun ⟨n, s⟩ => (G.group n).randomScalar s) encUnaryBytes encOptBytes
  /-- DH. -/ dhSharedSecret_poly : ComputableInPolyTime
    (fun ⟨n, e, sk⟩ => (G.group n).dhSharedSecret e sk)
    (encCallArg encByteList encByteList) encOptBytes
/-- View a `ByteNominalGroupFamily` as a traditional `ByteKEMFamily` (for UG/CG). -/
noncomputable def toKEM (G : ByteNominalGroupFamily) : ByteKEMFamily where
  kem n := ⟨(fun sk => some ((G.group n).publicKey sk, sk)) <$> (G.group n).sampleScalar,
    fun s => ((G.group n).randomScalar s).map fun sk => ((G.group n).publicKey sk, sk),
    fun _ => pure none, fun skT ctT => (G.group n).dhSharedSecret ctT skT⟩
  sizes n := ⟨(G.sizes n).nSeed, (G.sizes n).nElem, 0, (G.sizes n).nElem, (G.sizes n).nSS⟩
private theorem WellFormed.toKEM {G : ByteNominalGroupFamily} (hG : G.WellFormed) :
    G.toKEM.DecapsWellFormed := fun n _ ct ss h =>
  let ⟨e, hd, hs⟩ := (G.group n).dhSharedSecret_eq_some_iff.mp h
  ⟨(hG n).length_of_deserializeElement_eq_some ct e hd,
    (hG n).length_of_elementToSharedSecret_eq_some _ ss hs⟩
private theorem Efficient.toKEM {G : ByteNominalGroupFamily} (hG : G.Efficient) :
    G.toKEM.Efficient := by
  have ⟨_, _, _⟩ := (⟨hG.sampleScalar_ppt, hG.publicKey_poly, hG.randomScalar_poly⟩ : _ ∧ _ ∧ _)
  exact ⟨hG.nSeed_poly, hG.nElem_poly, by realize_ppt [ByteNominalGroupFamily.toKEM],
    by polytime [ByteNominalGroupFamily.toKEM],
    hG.dhSharedSecret_poly.comp (g := fun p : ℕ × List Byte × List Byte => (p.1, p.2.2, p.2.1))
      (by polytime)⟩
end ByteNominalGroupFamily
/-- Check that two optional values are both `some` and equal. -/
def optSomeEq {α : Type} [DecidableEq α] : Option α → Option α → Bool
  | some x, some y => decide (x = y)
  | _, _ => false
@[simp, scoped grind =] theorem optSomeEq_eq_true_iff {α : Type} [DecidableEq α]
    {x y : Option α} : optSomeEq x y = true ↔ ∃ a, x = some a ∧ y = some a := by
  cases x <;> cases y <;> grind [optSomeEq]
/-- Winning predicate for `LEAK-BIND-K-PK` ([ConnollyBarnesGrubbs2026], §§6.1.4, 6.2.2). -/
def isLeakBindKPKWin {PK SK CT SS Seed : Type} [DecidableEq PK] [DecidableEq SS]
    (E : ComponentKEM PK SK CT SS Seed) (ek₁ ek₂ : PK) (dk₁ dk₂ : SK) (c : BindKCTClaim CT) :
    Bool := decide (ek₁ ≠ ek₂) && optSomeEq (E.decaps dk₁ c.ct₁) (E.decaps dk₂ c.ct₂)
/-- Winning predicate for `LEAK-BIND-K-CT` ([ConnollyBarnesGrubbs2026], §§6.1.4, 6.2.2). -/
def isLeakBindKCTWin {PK SK CT SS Seed : Type} [DecidableEq CT] [DecidableEq SS]
    (E : ComponentKEM PK SK CT SS Seed) (dk : SK) (c : BindKCTClaim CT) : Bool :=
  decide (c.ct₁ ≠ c.ct₂) && optSomeEq (E.decaps dk c.ct₁) (E.decaps dk c.ct₂)
/-- Component `LEAK-BIND-K-PK` game ([ConnollyBarnesGrubbs2026], §6.1.4). -/
noncomputable def leakBindKPKGame (F : ByteKEMFamily)
    (A : LeakBindKPKInput (List Byte) → ProbComp ByteBindClaim) (n : ℕ) : ProbComp Bool := do
  match ← (F.kem n).generateKeyPair, ← (F.kem n).generateKeyPair with
  | some (ek₁, dk₁), some (ek₂, dk₂) =>
    return isLeakBindKPKWin (F.kem n) ek₁ ek₂ dk₁ dk₂ (← A ⟨n, ek₁, dk₁, ek₂, dk₂⟩)
  | _, _ => return false
/-- Component `LEAK-BIND-K-CT` game ([ConnollyBarnesGrubbs2026], §6.1.4). -/
noncomputable def leakBindKCTGame (F : ByteKEMFamily)
    (A : LeakBindKCTInput (List Byte) → ProbComp ByteBindClaim) (n : ℕ) : ProbComp Bool := do
  match ← (F.kem n).generateKeyPair with
  | some (ek, dk) => return isLeakBindKCTWin (F.kem n) dk (← A ⟨n, ek, dk⟩) | none => return false
/-- **Asymptotic `LEAK-BIND-K-PK` security** ([ConnollyBarnesGrubbs2026], §§6.1.4, 6.2.2). -/
def ByteKEMFamily.LeakBindKPK (F : ByteKEMFamily) : Prop :=
  ∀ A, IsPPTOn (encKPKIn (List Byte) encByteList) encBindClaim A →
    Negligible fun n => Experiment.succProbability (leakBindKPKGame F A n)
/-- **Asymptotic `LEAK-BIND-K-CT` security** ([ConnollyBarnesGrubbs2026], §§6.1.4, 6.2.2). -/
def ByteKEMFamily.LeakBindKCT (F : ByteKEMFamily) : Prop :=
  ∀ A, IsPPTOn (encKCTIn (List Byte) encByteList) encBindClaim A →
    Negligible fun n => Experiment.succProbability (leakBindKCTGame F A n)
/-! ### Section 2: Unified Binding Engine and Expanded-Key Standard-Model Theorems -/
/-- Keyed-KDF binding win predicate: `side` holds and both KDF inputs collide under `H hk`. -/
def isKDFBindWin (H : List Bool → List Bool → List Bool) (hk : List Bool) (side : Bool)
    (b₁? b₂? : Option (List Byte)) : Bool :=
  side && optSomeEq (b₁?.map (H hk ∘ encByteList)) (b₂?.map (H hk ∘ encByteList))
/-- Universal keyed-KDF binding engine parameterized by a key+claim runner `run n hk`. -/
noncomputable def runBind {Cfg : Type} (run : ℕ → List Bool → ProbComp (Option Cfg))
    (side : Cfg → Bool) (dec₁ dec₂ : ℕ → Cfg → Option (List Byte))
    (H : List Bool → List Bool → List Bool) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  match ← run n hk with
  | some cfg => return isKDFBindWin H hk (side cfg) (dec₁ n cfg) (dec₂ n cfg) | none => return false
/-- Universal collision-finder reduction from `runBind` to `CollisionResistant H`. -/
noncomputable def bindToCR {Cfg : Type} (run : ℕ → List Bool → ProbComp (Option Cfg))
    (dec₁ dec₂ : ℕ → Cfg → Option (List Byte)) : CollisionFinder := fun n hk => do
  match ← run n hk with
  | some cfg => return ((dec₁ n cfg).elim [] encByteList, (dec₂ n cfg).elim [] encByteList)
  | none => return ([], [])
/-- Standard-model runner sampling `setup n` and invoking `A (hk, inp)`. -/
noncomputable def setupRun {In Claim : Type} (setup : ℕ → ProbComp (Option In))
    (A : List Bool × In → ProbComp Claim) (n : ℕ) (hk : List Bool) :
    ProbComp (Option (In × Claim)) := do
  match ← setup n with | some inp => return some (inp, ← A (hk, inp)) | none => return none
/-- Sample two independent keys as a `LeakBindKPKInput SK`. -/
noncomputable def setupTwoKeys {SK : Type} (keyGen : ℕ → ProbComp (Option (List Byte × SK)))
    (n : ℕ) : ProbComp (Option (LeakBindKPKInput SK)) := do
  let k₁? ← keyGen n
  let k₂? ← keyGen n
  return k₁?.bind fun (ek₁, sk₁) => k₂?.map fun (ek₂, sk₂) => ⟨n, ek₁, sk₁, ek₂, sk₂⟩
/-- Keyed-KDF `LEAK-BIND-K-PK` game. -/
noncomputable abbrev keyedLeakBindKPKGame {SK : Type}
    (keyGen : ℕ → ProbComp (Option (List Byte × SK)))
    (decKDF : ℕ → SK → List Byte → Option (List Byte))
    (H : List Bool → List Bool → List Bool) (A : KeyedKPKAdv SK) (n : ℕ) : ProbComp Bool :=
  runBind (setupRun (setupTwoKeys keyGen) A) (fun ⟨i, _⟩ => decide (i.ek₁ ≠ i.ek₂))
    (fun n ⟨i, c⟩ => decKDF n i.dk₁ c.ct₁) (fun n ⟨i, c⟩ => decKDF n i.dk₂ c.ct₂) H n
/-- Keyed-KDF `LEAK-BIND-K-CT` game. -/
noncomputable abbrev keyedLeakBindKCTGame {SK : Type}
    (keyGen : ℕ → ProbComp (Option (List Byte × SK)))
    (decKDF : ℕ → SK → List Byte → Option (List Byte))
    (H : List Bool → List Bool → List Bool) (A : KeyedKCTAdv SK) (n : ℕ) : ProbComp Bool :=
  runBind (setupRun (fun n => (Option.map fun (ek, sk) => ⟨n, ek, sk⟩) <$> keyGen n) A)
    (fun ⟨_, c⟩ => decide (c.ct₁ ≠ c.ct₂))
    (fun n ⟨i, c⟩ => decKDF n i.dk c.ct₁) (fun n ⟨i, c⟩ => decKDF n i.dk c.ct₂) H n
section BindEngine
variable {Cfg : Type} {encCfg : Cfg ↪ List Bool} {run : ℕ → List Bool → ProbComp (Option Cfg)}
  {side : Cfg → Bool} {dec₁ dec₂ : ℕ → Cfg → Option (List Byte)}
  {H : List Bool → List Bool → List Bool}
private theorem runBind_le_add (run : ℕ → List Bool → ProbComp (Option Cfg)) (side wPQ : Cfg → Bool)
    (dec₁ dec₂ : ℕ → Cfg → Option (List Byte)) {n : ℕ}
    (hsplit : ∀ hk cfg, some cfg ∈ (ProbComp.eval (run n hk)).support → side cfg = true →
      ∀ b₁ b₂, dec₁ n cfg = some b₁ → dec₂ n cfg = some b₂ → b₁ = b₂ → wPQ cfg = true) :
    (ProbComp.eval (runBind run side dec₁ dec₂ H n)) true ≤
      (ProbComp.eval (collisionGame H (fun _ _ => true) (bindToCR run dec₁ dec₂) n)) true +
      (ProbComp.eval (do
        let hk ← BitString.sampleList n
        match ← run n hk with | some cfg => return wPQ cfg | none => return false)) true := by
  simp only [runBind, collisionGame, bindToCR, pmf_norm]
  refine PMF.bind_apply_le_add_on_support _ true fun hk _ =>
    PMF.bind_apply_le_add_on_support _ true fun c? hc? => ?_
  cases c? with | none => simp | some cfg =>
  simp only [ProbComp.eval_pure]
  cases hwin : isKDFBindWin H hk (side cfg) (dec₁ n cfg) (dec₂ n cfg) with | false => simp | true =>
  simp only [isKDFBindWin, Bool.and_eq_true, optSomeEq_eq_true_iff, Option.map_eq_some_iff,
    Function.comp_def] at hwin
  obtain ⟨hs, _, ⟨b₁, hb₁, rfl⟩, ⟨b₂, hb₂, hH⟩⟩ := hwin
  by_cases hbeq : b₁ = b₂
  · simp [hsplit hk cfg hc? hs b₁ b₂ hb₁ hb₂ hbeq]
  · have hc : isCollision H (fun _ _ => true) n hk ((dec₁ n cfg).elim [] encByteList)
        ((dec₂ n cfg).elim [] encByteList) = true := isCollision_eq_true_iff.mpr ⟨rfl, rfl,
      by simpa [hb₁, hb₂] using fun e => hbeq (encByteList.injective e),
      by simpa [hb₁, hb₂] using hH.symm⟩
    simp [hc]
private theorem succProbability_le_add_const {g g₁ g₂ : Game} {c : ℝ≥0}
    (h : g true ≤ g₁ true + g₂ true + (c : ℝ≥0∞)) :
    Game.succProbability g ≤ Game.succProbability g₁ + Game.succProbability g₂ + c := by
  ennreal_to_nnreal [Game.succProbability] using h
variable (hRun : IsPPT (encSilentOption encCfg) run)
  (hDec₁ : ComputableInPolyTime (fun p : ℕ × Cfg => dec₁ p.1 p.2)
    (encProd encUnary encCfg) encOptBytes)
  (hDec₂ : ComputableInPolyTime (fun p : ℕ × Cfg => dec₂ p.1 p.2)
    (encProd encUnary encCfg) encOptBytes)
include hRun hDec₁ hDec₂
/-- Uniform strict-PPT certificate for `bindToCR`. -/
theorem isPPT_bindToCR : IsPPT (encProd encBits encBits) (bindToCR run dec₁ dec₂) := by
  realize_ppt [bindToCR]
private theorem bind_of_cr_and_pq {pqGame : ℕ → ProbComp Bool} (hCR : CollisionResistant H)
    (hPQ : Negligible fun n => Experiment.succProbability (pqGame n))
    (hBound : ∀ n, (ProbComp.eval (runBind run side dec₁ dec₂ H n)) true ≤
      (ProbComp.eval (collisionGame H (fun _ _ => true) (bindToCR run dec₁ dec₂) n)) true +
      (ProbComp.eval (pqGame n)) true) :
    Negligible fun n => Experiment.succProbability (runBind run side dec₁ dec₂ H n) := by
  have hB := hCR.negligible _ (isPPT_bindToCR hRun hDec₁ hDec₂)
  have hle : ∀ n, Experiment.succProbability (runBind run side dec₁ dec₂ H n) ≤
      Experiment.succProbability (collisionGame H (fun _ _ => true) (bindToCR run dec₁ dec₂) n) +
      Experiment.succProbability (pqGame n) := fun n => by
    simpa only [add_zero] using succProbability_le_add_const (c := 0)
      (by simpa only [ENNReal.coe_zero, add_zero] using hBound n)
  negligible using hle
private theorem bind_of_cr (hCR : CollisionResistant H)
    (hInj : ∀ n hk cfg b₁ b₂, some cfg ∈ (ProbComp.eval (run n hk)).support →
      side cfg = true → dec₁ n cfg = some b₁ → dec₂ n cfg = some b₂ → b₁ ≠ b₂) :
    Negligible fun n => Experiment.succProbability (runBind run side dec₁ dec₂ H n) :=
  bind_of_cr_and_pq hRun hDec₁ hDec₂ (pqGame := fun _ => pure false) hCR
    (by simp [Experiment.succProbability, Game.succProbability]) fun n =>
    (runBind_le_add run side (fun _ => false) dec₁ dec₂ fun hk cfg hc hs b₁ b₂ h₁ h₂ heq =>
      absurd heq (hInj n hk cfg b₁ b₂ hc hs h₁ h₂)).trans <| by
      have hz : ∀ c? : Option Cfg, (ProbComp.eval (match c? with
          | some _ => pure false | none => pure false)) true = 0 := fun c? => by cases c? <;> simp
      simp [ProbComp.eval_bind, PMF.bind_apply, hz]
end BindEngine
private theorem mem_support_setupTwoKeys {SK Claim : Type}
    {keyGen : ℕ → ProbComp (Option (List Byte × SK))}
    {A : List Bool × LeakBindKPKInput SK → ProbComp Claim} {n : ℕ} {hk : List Bool}
    {inp : LeakBindKPKInput SK} {c : Claim}
    (h : some (inp, c) ∈ (ProbComp.eval (setupRun (setupTwoKeys keyGen) A n hk)).support) :
    some (inp.ek₁, inp.dk₁) ∈ (ProbComp.eval (keyGen n)).support ∧
      some (inp.ek₂, inp.dk₂) ∈ (ProbComp.eval (keyGen n)).support := by
  supp_cases h [setupRun] with ⟨i?, hi?, hrest⟩
  cases i? with | none => simp at hrest | some _ =>
  supp_cases hrest with ⟨_, _, hres⟩
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hres)
  supp_cases hi? [setupTwoKeys] with ⟨_, hk₁, _, hk₂, hres'⟩
  obtain ⟨⟨_, _⟩, rfl, h2⟩ := Option.bind_eq_some_iff.mp hres'.symm
  obtain ⟨⟨_, _⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp h2
  exact ⟨hk₁, hk₂⟩
section KeyedCR
variable {SK : Type} {encSK : SK ↪ List Bool} {keyGen : ℕ → ProbComp (Option (List Byte × SK))}
  {decKDF : ℕ → SK → List Byte → Option (List Byte)} {H : List Bool → List Bool → List Bool}
  (hCR : CollisionResistant H)
  (hKG : IsPPTOn encUnary (encSilentOption (encProd encByteList encSK)) keyGen)
  (hDec : ComputableInPolyTime (fun p : ℕ × SK × List Byte => decKDF p.1 p.2.1 p.2.2)
    (encCallArg encSK encByteList) encOptBytes)
include hCR hKG hDec
private theorem keyedBindKPK_of_cr {A : KeyedKPKAdv SK}
    (hA : IsPPTOn (encKeyedKPKIn encSK) encBindClaim A)
    (hInj : ∀ n ek₁ sk₁ ek₂ sk₂ ct₁ ct₂ b,
      some (ek₁, sk₁) ∈ (ProbComp.eval (keyGen n)).support →
      some (ek₂, sk₂) ∈ (ProbComp.eval (keyGen n)).support → ek₁ ≠ ek₂ →
      decKDF n sk₁ ct₁ = some b → decKDF n sk₂ ct₂ = some b → False) :
    Negligible fun n => Experiment.succProbability (keyedLeakBindKPKGame keyGen decKDF H A n) :=
  bind_of_cr (encCfg := encProd (encKPKIn SK encSK) encBindClaim)
    (by realize_ppt [setupRun, setupTwoKeys])
    (hDec.comp (g := fun p : KPKArg SK => (p.1, p.2.1.dk₁, p.2.2.ct₁)) (by polytime))
    (hDec.comp (g := fun p : KPKArg SK => (p.1, p.2.1.dk₂, p.2.2.ct₂)) (by polytime))
    hCR fun n _ ⟨_, _⟩ b₁ _ hi hs hb₁ hb₂ heq =>
      let ⟨hk₁, hk₂⟩ := mem_support_setupTwoKeys hi
      hInj n _ _ _ _ _ _ b₁ hk₁ hk₂ (decide_eq_true_eq.mp hs) hb₁ (heq ▸ hb₂)
private theorem keyedBindKCT_of_cr {A : KeyedKCTAdv SK}
    (hA : IsPPTOn (encKeyedKCTIn encSK) encBindClaim A)
    (hInj : ∀ n sk ct₁ ct₂ b, ct₁ ≠ ct₂ → decKDF n sk ct₁ = some b → decKDF n sk ct₂ = some b →
      False) :
    Negligible fun n => Experiment.succProbability (keyedLeakBindKCTGame keyGen decKDF H A n) :=
  bind_of_cr (encCfg := encProd (encKCTIn SK encSK) encBindClaim) (by realize_ppt [setupRun])
    (hDec.comp (g := fun p : KCTArg SK => (p.1, p.2.1.dk, p.2.2.ct₁)) (by polytime))
    (hDec.comp (g := fun p : KCTArg SK => (p.1, p.2.1.dk, p.2.2.ct₂)) (by polytime))
    hCR fun n _ ⟨i, c⟩ b₁ _ _ hs hb₁ hb₂ heq =>
      hInj n i.dk c.ct₁ c.ct₂ b₁ (decide_eq_true_eq.mp hs) hb₁ (heq ▸ hb₂)
end KeyedCR
/-! #### Wire Adapters and Standard-Model Expanded-Key `UG`, `CG`, `CK` Theorems -/
/-- Independent expanded-key generator combining `pq` with traditional `T`. -/
noncomputable def expandedKeyGenPair (pq T : ByteKEMFamily) (n : ℕ) :
    ProbComp (Option (List Byte × ByteHybridSK)) := do
  let p? ← (pq.kem n).generateKeyPair
  let t? ← (T.kem n).generateKeyPair
  return p?.bind fun (ekP, skP) => t?.map fun (ekT, skT) =>
    (encodeHybridPublicKeyBytes ⟨ekP, ekT⟩, ⟨skP, skT, ekP, ekT⟩)
/-- Wire-level hybrid KDF input extraction parameterized by combiner framing `combine`. -/
def wireDecKDF (pq T : ByteKEMFamily)
    (combine : ℕ → ByteHybridSK → List Byte × List Byte → List Byte → List Byte → List Byte)
    (n : ℕ) (sk : ByteHybridSK) (ctBytes : List Byte) : Option (List Byte) :=
  (splitBytes (pq.sizes n).nCT (T.sizes n).nCT ctBytes).bind fun ct =>
    ((pq.kem n).decaps sk.skPQ ct.1).bind fun ssP =>
      ((T.kem n).decaps sk.skTrad ct.2).map fun ssT => combine n sk ct ssP ssT
/-- Wire-level UG expanded-key KDF input extraction (`encodeUniversalBytes`). -/
noncomputable abbrev ugExpandedDecKDF (pq : ByteKEMFamily) (grp : ByteNominalGroupFamily)
    (label : ℕ → List Byte) := wireDecKDF pq grp.toKEM fun n sk ct ssP ssT =>
  encodeUniversalBytes ⟨ssP, ssT, ct.1, ct.2, sk.pkPQ, sk.pkTrad, label n⟩
/-- Wire-level `C2PRI` expanded-key KDF input extraction (`encodeC2PRIBytes`, covering CG/CK). -/
abbrev c2priExpandedDecKDF (pq T : ByteKEMFamily) (label : ℕ → List Byte) :=
  wireDecKDF pq T fun n sk ct ssP ssT => encodeC2PRIBytes ⟨ssP, ssT, ct.2, sk.pkTrad, label n⟩
/-- Pair of PQ ciphertext byte slices extracted from a hybrid binding claim. -/
abbrev pqCTPair (pq T : ByteKEMFamily) (n : ℕ) (c : ByteBindClaim) : ByteBindClaim :=
  ⟨(splitBytes (pq.sizes n).nCT (T.sizes n).nCT c.ct₁).elim [] Prod.fst,
    (splitBytes (pq.sizes n).nCT (T.sizes n).nCT c.ct₂).elim [] Prod.fst⟩
section ExpandedKeyProofs
variable {pq T : ByteKEMFamily} {grp : ByteNominalGroupFamily}
  {H : List Bool → List Bool → List Bool} {label : ℕ → List Byte}
private theorem isPPTOn_expandedKeyGenPair (hPQ : pq.Efficient) (hT : T.Efficient) :
    IsPPTOn encUnary (encSilentOption (encProd encByteList encHybridSK))
      (expandedKeyGenPair pq T) := by
  have ⟨_, _⟩ := (⟨hPQ.generateKeyPair_ppt, hT.generateKeyPair_ppt⟩ : _ ∧ _)
  realize_ppt [expandedKeyGenPair, encodeHybridPublicKeyBytes]
private theorem poly_wireDecKDF (hPQ : pq.Efficient) (hT : T.Efficient)
    {combine : ℕ → ByteHybridSK → List Byte × List Byte → List Byte → List Byte → List Byte}
    (hC : ComputableInPolyTime
      (fun p : (((ℕ × ByteHybridSK × List Byte) × List Byte × List Byte) × List Byte) ×
        List Byte => combine p.1.1.1.1 p.1.1.1.2.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encCallArg encHybridSK encByteList)
        (encProd encByteList encByteList)) encByteList) encByteList) encByteList) :
    PolyDec encHybridSK (wireDecKDF pq T combine) := by
  have ⟨_, _⟩ := (⟨hPQ.nCT_poly, hT.nCT_poly⟩ : _ ∧ _)
  exact poly_optBind (poly_splitBytes (by polytime) (by polytime) (by polytime)) <|
    poly_optBind (hPQ.decaps_poly.comp
      (g := fun p : (ℕ × ByteHybridSK × List Byte) × List Byte × List Byte =>
        (p.1.1, p.1.2.1.skPQ, p.2.1)) (by polytime)) <|
    .optionMapWithInput (hT.decaps_poly.comp
      (g := fun p : ((ℕ × ByteHybridSK × List Byte) × List Byte × List Byte) × List Byte =>
        (p.1.1.1, p.1.1.2.1.skTrad, p.1.2.2)) (by polytime)) hC
private theorem poly_ugExpandedDecKDF (hPQ : pq.Efficient) (hGrp : grp.Efficient)
    (hLabel : ComputableInPolyTime label encUnary encByteList) :
    PolyDec encHybridSK (ugExpandedDecKDF pq grp label) :=
  poly_wireDecKDF hPQ hGrp.toKEM (by polytime [encodeUniversalBytes])
private theorem poly_c2priExpandedDecKDF (hPQ : pq.Efficient) (hT : T.Efficient)
    (hLabel : ComputableInPolyTime label encUnary encByteList) :
    PolyDec encHybridSK (c2priExpandedDecKDF pq T label) :=
  poly_wireDecKDF hPQ hT (by polytime [encodeC2PRIBytes])
/-- **Joint wire-level injectivity of `ugExpandedDecKDF`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem ugExpandedDecKDF_inj (hPQWF : pq.WellFormed) (hGrpWF : grp.WellFormed) {n : ℕ}
    {sk₁ sk₂ : ByteHybridSK} {ct₁ ct₂ b : List Byte} (hpk : sk₁.pkPQ.length = sk₂.pkPQ.length)
    (hb₁ : ugExpandedDecKDF pq grp label n sk₁ ct₁ = some b)
    (hb₂ : ugExpandedDecKDF pq grp label n sk₂ ct₂ = some b) :
    encodeHybridPublicKeyBytes sk₁.publicKey = encodeHybridPublicKeyBytes sk₂.publicKey ∧
      ct₁ = ct₂ := by
  simp only [ugExpandedDecKDF, wireDecKDF, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hb₁ hb₂
  obtain ⟨⟨c₁, hc₁, _, hp₁, _, ht₁, rfl⟩, ⟨c₂, hc₂, _, hp₂, _, ht₂, heq⟩⟩ := And.intro hb₁ hb₂
  have ⟨hP, hG⟩ := And.intro (hPQWF n).decaps_lengths (hGrpWF.toKEM n)
  have hinp := encodeUniversalBytes_injective
    (inp₁ := ⟨_, _, c₁.1, c₁.2, sk₁.pkPQ, sk₁.pkTrad, label n⟩)
    (inp₂ := ⟨_, _, c₂.1, c₂.2, sk₂.pkPQ, sk₂.pkTrad, label n⟩) rfl
    ((hP _ _ _ hp₁).2.2.trans (hP _ _ _ hp₂).2.2.symm)
    ((hG _ _ _ ht₁).2.trans (hG _ _ _ ht₂).2.symm)
    ((hP _ _ _ hp₁).2.1.trans (hP _ _ _ hp₂).2.1.symm)
    ((hG _ _ _ ht₁).1.trans (hG _ _ _ ht₂).1.symm) hpk heq.symm
  exact ⟨congrArg₂ (· ++ ·) (congrArg QSFInput.pkPQ hinp) (congrArg QSFInput.pkTrad hinp),
    (splitBytes_eq_some_iff.mp hc₁).2.2.symm.trans <|
      (congrArg₂ (· ++ ·) (congrArg QSFInput.ctPQ hinp) (congrArg QSFInput.ctTrad hinp)).trans
        (splitBytes_eq_some_iff.mp hc₂).2.2⟩
private theorem mem_support_expandedKeyGenPair {n : ℕ} (hPQWF : pq.WellFormed) {ek : List Byte}
    {sk : ByteHybridSK} (h : some (ek, sk) ∈ (ProbComp.eval (expandedKeyGenPair pq T n)).support) :
    ek = encodeHybridPublicKeyBytes sk.publicKey ∧ sk.pkPQ.length = (pq.sizes n).nEK := by
  supp_cases h [expandedKeyGenPair] with ⟨p?, hp?, _, _, hres⟩
  obtain ⟨⟨ekP, skP⟩, rfl, h2⟩ := Option.bind_eq_some_iff.mp hres.symm
  obtain ⟨⟨_, _⟩, rfl, hpair⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  exact ⟨rfl, ((hPQWF n).generate_lengths (ekP, skP) hp?).1⟩
private noncomputable def expandedC2PRIKPKToPQ (pq T : ByteKEMFamily)
    (A : KeyedKPKAdv ByteHybridSK) :
    LeakBindKPKInput (List Byte) → ProbComp ByteBindClaim := fun inp => do
  let hk ← BitString.sampleList inp.secParam
  match ← (T.kem inp.secParam).generateKeyPair, ← (T.kem inp.secParam).generateKeyPair with
  | some (ekT₁, skT₁), some (ekT₂, skT₂) =>
    return pqCTPair pq T inp.secParam (← A (hk, ⟨inp.secParam,
      encodeHybridPublicKeyBytes ⟨inp.ek₁, ekT₁⟩, ⟨inp.dk₁, skT₁, inp.ek₁, ekT₁⟩,
      encodeHybridPublicKeyBytes ⟨inp.ek₂, ekT₂⟩, ⟨inp.dk₂, skT₂, inp.ek₂, ekT₂⟩⟩))
  | _, _ => return ⟨[], []⟩
private noncomputable def expandedC2PRIKCTToPQ (pq T : ByteKEMFamily)
    (A : KeyedKCTAdv ByteHybridSK) :
    LeakBindKCTInput (List Byte) → ProbComp ByteBindClaim := fun inp => do
  let hk ← BitString.sampleList inp.secParam
  match ← (T.kem inp.secParam).generateKeyPair with
  | some (ekT, skT) =>
    return pqCTPair pq T inp.secParam (← A (hk, ⟨inp.secParam,
      encodeHybridPublicKeyBytes ⟨inp.ek, ekT⟩, ⟨inp.dk, skT, inp.ek, ekT⟩⟩))
  | none => return ⟨[], []⟩
private theorem isPPTOn_expandedC2PRIKPKToPQ (hPQ : pq.Efficient) (hT : T.Efficient)
    {A : KeyedKPKAdv ByteHybridSK} (hA : IsPPTOn (encKeyedKPKIn encHybridSK) encBindClaim A) :
    IsPPTOn (encKPKIn (List Byte) encByteList) encBindClaim (expandedC2PRIKPKToPQ pq T A) := by
  have ⟨_, _, _⟩ := (⟨hPQ.nCT_poly, hT.nCT_poly, hT.generateKeyPair_ppt⟩ : _ ∧ _ ∧ _)
  realize_ppt [expandedC2PRIKPKToPQ, encodeHybridPublicKeyBytes, pqCTPair, splitBytes]
private theorem isPPTOn_expandedC2PRIKCTToPQ (hPQ : pq.Efficient) (hT : T.Efficient)
    {A : KeyedKCTAdv ByteHybridSK} (hA : IsPPTOn (encKeyedKCTIn encHybridSK) encBindClaim A) :
    IsPPTOn (encKCTIn (List Byte) encByteList) encBindClaim (expandedC2PRIKCTToPQ pq T A) := by
  have ⟨_, _, _⟩ := (⟨hPQ.nCT_poly, hT.nCT_poly, hT.generateKeyPair_ppt⟩ : _ ∧ _ ∧ _)
  realize_ppt [expandedC2PRIKCTToPQ, encodeHybridPublicKeyBytes, pqCTPair, splitBytes]
private theorem wireC2PRI_split {n : ℕ} (hPQWF : pq.WellFormed) (hTWF : T.DecapsWellFormed)
    {sk₁ sk₂ : ByteHybridSK} {ct₁ ct₂ b : List Byte}
    (hb₁ : c2priExpandedDecKDF pq T label n sk₁ ct₁ = some b)
    (hb₂ : c2priExpandedDecKDF pq T label n sk₂ ct₂ = some b) :
    sk₁.pkTrad = sk₂.pkTrad ∧ ∃ c₁ c₂ ssP,
      splitBytes (pq.sizes n).nCT (T.sizes n).nCT ct₁ = some c₁ ∧
      splitBytes (pq.sizes n).nCT (T.sizes n).nCT ct₂ = some c₂ ∧ c₁.2 = c₂.2 ∧
      (pq.kem n).decaps sk₁.skPQ c₁.1 = some ssP ∧ (pq.kem n).decaps sk₂.skPQ c₂.1 = some ssP := by
  simp only [c2priExpandedDecKDF, wireDecKDF, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hb₁ hb₂
  obtain ⟨⟨c₁, hc₁, ssP₁, hp₁, _, ht₁, rfl⟩, ⟨c₂, hc₂, _, hp₂, _, ht₂, heq⟩⟩ := And.intro hb₁ hb₂
  have hP := (hPQWF n).decaps_lengths
  have hinp := encodeC2PRIBytes_injective
    (inp₁ := ⟨ssP₁, _, c₁.2, sk₁.pkTrad, label n⟩) (inp₂ := ⟨_, _, c₂.2, sk₂.pkTrad, label n⟩) rfl
    ((hP _ _ _ hp₁).2.2.trans (hP _ _ _ hp₂).2.2.symm)
    ((hTWF n _ _ _ ht₁).2.trans (hTWF n _ _ _ ht₂).2.symm)
    ((hTWF n _ _ _ ht₁).1.trans (hTWF n _ _ _ ht₂).1.symm) heq.symm
  exact ⟨congrArg C2PRIInput.pkTrad hinp, c₁, c₂, ssP₁, hc₁, hc₂,
    congrArg C2PRIInput.ctTrad hinp, hp₁,
    hp₂.trans (congrArg some (congrArg C2PRIInput.ssPQ hinp).symm)⟩
private theorem c2pri_eq_implies_pq_kpk {n : ℕ} (hPQWF : pq.WellFormed) (hTWF : T.DecapsWellFormed)
    {ek₁ ek₂ : List Byte} {sk₁ sk₂ : ByteHybridSK} {claim : ByteBindClaim}
    (he₁ : ek₁ = encodeHybridPublicKeyBytes sk₁.publicKey)
    (he₂ : ek₂ = encodeHybridPublicKeyBytes sk₂.publicKey) (hne : ek₁ ≠ ek₂) {b : List Byte}
    (hb₁ : c2priExpandedDecKDF pq T label n sk₁ claim.ct₁ = some b)
    (hb₂ : c2priExpandedDecKDF pq T label n sk₂ claim.ct₂ = some b) :
    isLeakBindKPKWin (pq.kem n) sk₁.pkPQ sk₂.pkPQ sk₁.skPQ sk₂.skPQ
      (pqCTPair pq T n claim) = true := by
  obtain ⟨hpkT, _, _, ssP, hc₁, hc₂, _, hp₁, hp₂⟩ := wireC2PRI_split hPQWF hTWF hb₁ hb₂
  simp only [isLeakBindKPKWin, Bool.and_eq_true, decide_eq_true_eq, optSomeEq_eq_true_iff,
    hc₁, hc₂, Option.elim_some]
  exact ⟨fun h => hne (he₁.trans ((congrArg₂ (· ++ ·) h hpkT).trans he₂.symm)), ssP, hp₁, hp₂⟩
private theorem c2pri_eq_implies_pq_kct {n : ℕ} (hPQWF : pq.WellFormed) (hTWF : T.DecapsWellFormed)
    {sk : ByteHybridSK} {claim : ByteBindClaim} (hne : claim.ct₁ ≠ claim.ct₂) {b : List Byte}
    (hb₁ : c2priExpandedDecKDF pq T label n sk claim.ct₁ = some b)
    (hb₂ : c2priExpandedDecKDF pq T label n sk claim.ct₂ = some b) :
    isLeakBindKCTWin (pq.kem n) sk.skPQ (pqCTPair pq T n claim) = true := by
  obtain ⟨_, _, _, ssP, hc₁, hc₂, hctT, hp₁, hp₂⟩ := wireC2PRI_split hPQWF hTWF hb₁ hb₂
  simp only [isLeakBindKCTWin, Bool.and_eq_true, decide_eq_true_eq, optSomeEq_eq_true_iff,
    hc₁, hc₂, Option.elim_some]
  exact ⟨fun h => hne <| (splitBytes_eq_some_iff.mp hc₁).2.2.symm.trans <|
    (congrArg₂ (· ++ ·) h hctT).trans (splitBytes_eq_some_iff.mp hc₂).2.2, ssP, hp₁, hp₂⟩
section ExpandedTheorems
variable (hCR : CollisionResistant H) (hPQWF : pq.WellFormed) (hPQE : pq.Efficient)
  (hLabel : ComputableInPolyTime label encUnary encByteList)
include hCR hPQWF hPQE hLabel
/-- **Standard-model expanded-key UG `LEAK-BIND-K-PK`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem ugExpanded_leakBindKPK_of_collisionResistant (hGrpWF : grp.WellFormed)
    (hGrpE : grp.Efficient) (A : KeyedKPKAdv ByteHybridSK)
    (hA : IsPPTOn (encKeyedKPKIn encHybridSK) encBindClaim A) : Negligible fun n =>
      Experiment.succProbability (keyedLeakBindKPKGame (expandedKeyGenPair pq grp.toKEM)
        (ugExpandedDecKDF pq grp label) H A n) :=
  keyedBindKPK_of_cr hCR (isPPTOn_expandedKeyGenPair hPQE hGrpE.toKEM)
    (poly_ugExpandedDecKDF hPQE hGrpE hLabel) hA fun _ _ _ _ _ _ _ _ hk₁ hk₂ hne hb₁ hb₂ =>
    let ⟨he₁, hl₁⟩ := mem_support_expandedKeyGenPair hPQWF hk₁
    let ⟨he₂, hl₂⟩ := mem_support_expandedKeyGenPair hPQWF hk₂
    hne (he₁.trans <|
      (ugExpandedDecKDF_inj hPQWF hGrpWF (hl₁.trans hl₂.symm) hb₁ hb₂).1.trans he₂.symm)
/-- **Standard-model expanded-key UG `LEAK-BIND-K-CT`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem ugExpanded_leakBindKCT_of_collisionResistant (hGrpWF : grp.WellFormed)
    (hGrpE : grp.Efficient) (A : KeyedKCTAdv ByteHybridSK)
    (hA : IsPPTOn (encKeyedKCTIn encHybridSK) encBindClaim A) : Negligible fun n =>
      Experiment.succProbability (keyedLeakBindKCTGame (expandedKeyGenPair pq grp.toKEM)
        (ugExpandedDecKDF pq grp label) H A n) :=
  keyedBindKCT_of_cr hCR (isPPTOn_expandedKeyGenPair hPQE hGrpE.toKEM)
    (poly_ugExpandedDecKDF hPQE hGrpE hLabel) hA fun _ _ _ _ _ hne hb₁ hb₂ =>
    hne (ugExpandedDecKDF_inj hPQWF hGrpWF rfl hb₁ hb₂).2
/-- **Standard-model expanded-key CK `LEAK-BIND-K-PK`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem ckExpanded_leakBindKPK (hPQBind : pq.LeakBindKPK) (hTWF : T.DecapsWellFormed)
    (hTE : T.Efficient) (A : KeyedKPKAdv ByteHybridSK)
    (hA : IsPPTOn (encKeyedKPKIn encHybridSK) encBindClaim A) :
    Negligible fun n => Experiment.succProbability (keyedLeakBindKPKGame
      (expandedKeyGenPair pq T) (c2priExpandedDecKDF pq T label) H A n) := by
  have ⟨_, hDec⟩ := And.intro (isPPTOn_expandedKeyGenPair hPQE hTE)
    (poly_c2priExpandedDecKDF hPQE hTE hLabel)
  refine bind_of_cr_and_pq (by realize_ppt [setupRun, setupTwoKeys])
    (hDec.comp (g := fun p : KPKArg ByteHybridSK => (p.1, p.2.1.dk₁, p.2.2.ct₁)) (by polytime))
    (hDec.comp (g := fun p : KPKArg ByteHybridSK => (p.1, p.2.1.dk₂, p.2.2.ct₂)) (by polytime)) hCR
    (hPQBind _ (isPPTOn_expandedC2PRIKPKToPQ hPQE hTE hA)) fun n =>
    (runBind_le_add _ _ (fun p => isLeakBindKPKWin (pq.kem n) p.1.dk₁.pkPQ p.1.dk₂.pkPQ
      p.1.dk₁.skPQ p.1.dk₂.skPQ (pqCTPair pq T n p.2)) _ _
      fun _ ⟨_, _⟩ hi hs _ _ h₁ h₂ heq =>
        let ⟨hk₁, hk₂⟩ := mem_support_setupTwoKeys hi
        c2pri_eq_implies_pq_kpk hPQWF hTWF (mem_support_expandedKeyGenPair hPQWF hk₁).1
          (mem_support_expandedKeyGenPair hPQWF hk₂).1 (decide_eq_true_eq.mp hs) h₁
          (heq ▸ h₂)).trans (add_le_add le_rfl <| by
      simp only [setupRun, setupTwoKeys, expandedKeyGenPair, leakBindKPKGame, expandedC2PRIKPKToPQ,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      pmf_hoist (ProbComp.eval (pq.kem n).generateKeyPair)
      let M {α} {μ : PMF α} {f g} := @PMF.bind_apply_mono_on_support α Bool μ f g true
      refine M fun p1 _ => M fun p2 _ => ?_
      cases p1 with | none => simp [PMF.bind_const] | some _ =>
      cases p2 with | none => simp [PMF.bind_const] | some _ =>
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
      exact M fun _ _ => M fun t1 _ => M fun t2 _ => by cases t1 <;> cases t2 <;> simp)
/-- **Standard-model expanded-key CK `LEAK-BIND-K-CT`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem ckExpanded_leakBindKCT (hPQBind : pq.LeakBindKCT) (hTWF : T.DecapsWellFormed)
    (hTE : T.Efficient) (A : KeyedKCTAdv ByteHybridSK)
    (hA : IsPPTOn (encKeyedKCTIn encHybridSK) encBindClaim A) :
    Negligible fun n => Experiment.succProbability (keyedLeakBindKCTGame
      (expandedKeyGenPair pq T) (c2priExpandedDecKDF pq T label) H A n) := by
  have ⟨_, hDec⟩ := And.intro (isPPTOn_expandedKeyGenPair hPQE hTE)
    (poly_c2priExpandedDecKDF hPQE hTE hLabel)
  refine bind_of_cr_and_pq (by realize_ppt [setupRun])
    (hDec.comp (g := fun p : KCTArg ByteHybridSK => (p.1, p.2.1.dk, p.2.2.ct₁)) (by polytime))
    (hDec.comp (g := fun p : KCTArg ByteHybridSK => (p.1, p.2.1.dk, p.2.2.ct₂)) (by polytime)) hCR
    (hPQBind _ (isPPTOn_expandedC2PRIKCTToPQ hPQE hTE hA)) fun n =>
    (runBind_le_add _ _ (fun p => isLeakBindKCTWin (pq.kem n) p.1.dk.skPQ
      (pqCTPair pq T n p.2)) _ _ fun _ ⟨_, _⟩ _ hs _ _ h₁ h₂ heq =>
      c2pri_eq_implies_pq_kct hPQWF hTWF (decide_eq_true_eq.mp hs) h₁ (heq ▸ h₂)).trans
    (add_le_add le_rfl <| by
      simp only [setupRun, expandedKeyGenPair, leakBindKCTGame, expandedC2PRIKCTToPQ, pmf_norm]
      pmf_hoist (ProbComp.eval (pq.kem n).generateKeyPair)
      refine PMF.bind_apply_mono_on_support _ true fun p1 _ => ?_
      cases p1 with | none => simp [PMF.bind_const] | some _ =>
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
      exact PMF.bind_apply_mono_on_support _ true fun _ _ =>
        PMF.bind_apply_mono_on_support _ true fun t1 _ => by cases t1 <;> simp)
/-- **Standard-model expanded-key CG `LEAK-BIND-K-PK`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem cgExpanded_leakBindKPK (hPQBind : pq.LeakBindKPK) (hGrpWF : grp.WellFormed)
    (hGrpE : grp.Efficient) (A : KeyedKPKAdv ByteHybridSK)
    (hA : IsPPTOn (encKeyedKPKIn encHybridSK) encBindClaim A) : Negligible fun n =>
      Experiment.succProbability (keyedLeakBindKPKGame (expandedKeyGenPair pq grp.toKEM)
        (c2priExpandedDecKDF pq grp.toKEM label) H A n) :=
  ckExpanded_leakBindKPK hCR hPQWF hPQE hLabel hPQBind hGrpWF.toKEM hGrpE.toKEM A hA
/-- **Standard-model expanded-key CG `LEAK-BIND-K-CT`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem cgExpanded_leakBindKCT (hPQBind : pq.LeakBindKCT) (hGrpWF : grp.WellFormed)
    (hGrpE : grp.Efficient) (A : KeyedKCTAdv ByteHybridSK)
    (hA : IsPPTOn (encKeyedKCTIn encHybridSK) encBindClaim A) : Negligible fun n =>
      Experiment.succProbability (keyedLeakBindKCTGame (expandedKeyGenPair pq grp.toKEM)
        (c2priExpandedDecKDF pq grp.toKEM label) H A n) :=
  ckExpanded_leakBindKCT hCR hPQWF hPQE hLabel hPQBind hGrpWF.toKEM hGrpE.toKEM A hA
end ExpandedTheorems
/-! ### Section 3: Shared-Seed Format — Explicit Model Split (PR `#130`, Section 6.4.2) -/
/-- Decode expanded `PRG` output bits `(sP ‖ sT)` into `(ek, sk)` (`expandDecapsKeyG/K`). -/
def expandFromPRGBits (pq T : ByteKEMFamily) (n : ℕ) (prgBits : List Bool) :
    Option (List Byte × ByteHybridSK) :=
  (splitBytes (pq.sizes n).nSeed (T.sizes n).nSeed (Decoder.byteList.decode prgBits)).bind fun p =>
    ((pq.kem n).deriveKeyPair p.1).bind fun pqk =>
      ((T.kem n).deriveKeyPair p.2).map fun tk =>
        (encodeHybridPublicKeyBytes ⟨pqk.1, tk.1⟩, ⟨pqk.2, tk.2, pqk.1, tk.1⟩)
private theorem poly_expandFromPRGBits (hPQ : pq.Efficient) (hT : T.Efficient) :
    ComputableInPolyTime (fun p : ℕ × List Bool => expandFromPRGBits pq T p.1 p.2)
      (encProd encUnary encBits) (encSilentOption (encProd encByteList encHybridSK)) := by
  have ⟨_, _, _⟩ := (⟨hPQ.nSeed_poly, hT.nSeed_poly, Decoder.byteList.computableInPolyTime⟩ :
    _ ∧ _ ∧ _)
  exact poly_optBind (poly_splitBytes (by polytime) (by polytime) (by polytime)) <|
    poly_optBind (hPQ.deriveKeyPair_poly.comp
      (g := fun p : (ℕ × List Bool) × List Byte × List Byte => (p.1.1, p.2.1)) (by polytime)) <|
    .optionMapWithInput (hT.deriveKeyPair_poly.comp
      (g := fun p : ((ℕ × List Bool) × List Byte × List Byte) × List Byte × List Byte =>
        (p.1.1.1, p.1.2.2)) (by polytime)) (by polytime [encodeHybridPublicKeyBytes])
/-! #### 3A. Shared-Seed `UG` in the Standard Model (Fixed `PRG`, `CollisionResistant H` Alone) -/
/-- Shared-seed UG key generator sampling a `seedLen n`-byte seed and expanding it via `prg`. -/
noncomputable def ugSharedSeedKeyGen (pq : ByteKEMFamily) (grp : ByteNominalGroupFamily)
    (prg : ℕ → List Byte → List Byte) (seedLen : ℕ → ℕ) (n : ℕ) :
    ProbComp (Option (List Byte × List Byte)) := do
  let seed ← sampleBytes (seedLen n)
  return (expandFromPRGBits pq grp.toKEM n (encByteList (prg n seed))).map fun p => (p.1, seed)
/-- Shared-seed UG KDF input extraction re-expanding `seed` on decapsulation. -/
noncomputable def ugSharedSeedDecKDF (pq : ByteKEMFamily) (grp : ByteNominalGroupFamily)
    (prg : ℕ → List Byte → List Byte) (label : ℕ → List Byte) (n : ℕ)
    (seed ctBytes : List Byte) : Option (List Byte) :=
  (expandFromPRGBits pq grp.toKEM n (encByteList (prg n seed))).bind fun p =>
    ugExpandedDecKDF pq grp label n p.2 ctBytes
section SharedSeedUG
variable {prg : ℕ → List Byte → List Byte} {seedLen : ℕ → ℕ} (hPQE : pq.Efficient)
  (hGrpE : grp.Efficient)
  (hPRG : ComputableInPolyTime (fun p : ℕ × List Byte => prg p.1 p.2) encUnaryBytes encByteList)
include hPQE hGrpE hPRG
private theorem isPPTOn_ugSharedSeedKeyGen
    (hSeed : ComputableInPolyTime seedLen encUnary encUnary) :
    IsPPTOn encUnary encOptBytePair (ugSharedSeedKeyGen pq grp prg seedLen) := by
  have _ := (poly_expandFromPRGBits hPQE hGrpE.toKEM).comp
    (g := fun p : ℕ × List Byte => (p.1, encByteList (prg p.1 p.2))) (by polytime)
  realize_ppt [ugSharedSeedKeyGen]
private theorem poly_ugSharedSeedDecKDF (hLabel : ComputableInPolyTime label encUnary encByteList) :
    PolyDec encByteList (ugSharedSeedDecKDF pq grp prg label) :=
  poly_optBind (eB := encProd encByteList encHybridSK)
    ((poly_expandFromPRGBits hPQE hGrpE.toKEM).comp
      (g := fun p : ℕ × List Byte × List Byte => (p.1, encByteList (prg p.1 p.2.1))) (by polytime))
    ((poly_ugExpandedDecKDF hPQE hGrpE hLabel).comp
      (g := fun p : (ℕ × List Byte × List Byte) × List Byte × ByteHybridSK =>
        (p.1.1, p.2.2, p.1.2.2)) (by polytime))
variable (hCR : CollisionResistant H) (hPQWF : pq.WellFormed) (hGrpWF : grp.WellFormed)
  (hSeed : ComputableInPolyTime seedLen encUnary encUnary)
  (hLabel : ComputableInPolyTime label encUnary encByteList)
include hCR hPQWF hGrpWF hSeed hLabel
/-- **Standard-model shared-seed UG `LEAK-BIND-K-PK`** (PR `#130`, §6.4.2; any polytime `prg`). -/
theorem ugSharedSeed_leakBindKPK_of_collisionResistant (A : KeyedKPKAdv (List Byte))
    (hA : IsPPTOn (encKeyedKPKIn encByteList) encBindClaim A) :
    Negligible fun n => Experiment.succProbability (keyedLeakBindKPKGame
      (ugSharedSeedKeyGen pq grp prg seedLen) (ugSharedSeedDecKDF pq grp prg label) H A n) := by
  refine keyedBindKPK_of_cr hCR (isPPTOn_ugSharedSeedKeyGen hPQE hGrpE hPRG hSeed)
    (poly_ugSharedSeedDecKDF hPQE hGrpE hPRG hLabel) hA
    fun n _ _ _ _ _ _ _ hk₁ hk₂ hne hb₁ hb₂ => ?_
  have hex {ek s ct b}
      (h : some (ek, s) ∈ (ProbComp.eval (ugSharedSeedKeyGen pq grp prg seedLen n)).support)
      (hb : ugSharedSeedDecKDF pq grp prg label n s ct = some b) :
      ∃ sk, ek = encodeHybridPublicKeyBytes sk.publicKey ∧
        sk.pkPQ.length = (pq.sizes n).nEK ∧ ugExpandedDecKDF pq grp label n sk ct = some b := by
    supp_cases h [ugSharedSeedKeyGen] with ⟨s', _, hmap⟩
    obtain ⟨⟨_, sk⟩, hE, hpair⟩ := Option.map_eq_some_iff.mp hmap.symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    simp only [ugSharedSeedDecKDF, hE, Option.bind_some] at hb
    simp only [expandFromPRGBits, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
    obtain ⟨⟨sP, _⟩, _, _, hpq, _, _, hmk⟩ := hE
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
    exact ⟨_, rfl, ((hPQWF n).derive_lengths sP _ hpq).2.1, hb⟩
  obtain ⟨⟨_, he₁, hl₁, hd₁⟩, ⟨_, he₂, hl₂, hd₂⟩⟩ := And.intro (hex hk₁ hb₁) (hex hk₂ hb₂)
  exact hne (he₁.trans <|
    (ugExpandedDecKDF_inj hPQWF hGrpWF (hl₁.trans hl₂.symm) hd₁ hd₂).1.trans he₂.symm)
/-- **Standard-model shared-seed UG `LEAK-BIND-K-CT`** (PR `#130`, §6.4.2; any polytime `prg`). -/
theorem ugSharedSeed_leakBindKCT_of_collisionResistant (A : KeyedKCTAdv (List Byte))
    (hA : IsPPTOn (encKeyedKCTIn encByteList) encBindClaim A) :
    Negligible fun n => Experiment.succProbability (keyedLeakBindKCTGame
      (ugSharedSeedKeyGen pq grp prg seedLen) (ugSharedSeedDecKDF pq grp prg label) H A n) := by
  refine keyedBindKCT_of_cr hCR (isPPTOn_ugSharedSeedKeyGen hPQE hGrpE hPRG hSeed)
    (poly_ugSharedSeedDecKDF hPQE hGrpE hPRG hLabel) hA fun _ _ _ _ _ hne hb₁ hb₂ => ?_
  simp only [ugSharedSeedDecKDF, Option.bind_eq_some_iff] at hb₁ hb₂
  obtain ⟨⟨_, hE₁, hd₁⟩, ⟨_, hE₂, hd₂⟩⟩ := And.intro hb₁ hb₂
  cases hE₁.symm.trans hE₂
  exact hne (ugExpandedDecKDF_inj hPQWF hGrpWF rfl hd₁ hd₂).2
end SharedSeedUG
end ExpandedKeyProofs
/-! #### 3B. Shared-Seed `CG` and `CK` in the Programmable `PRG` Random Oracle Model -/
/-- Lazy programmable `PRG` RO mapping `(8 * seedLen)`-bit seeds to `(8 * outLen)` bits. -/
noncomputable def prgRandomOracle (seedLen outLen : ℕ) (query : List Bool) (cache : ROCache) :
    ProbComp (List Bool × ROCache) := cachedSamplerOracle (fun q => q.length == 8 * seedLen)
  (BitString.sampleList (8 * outLen)) query cache
/-- Two-stage programmable-`PRG`-ROM adversary (PR `#130`, §6.4.2). -/
structure SharedSeedROMAdv (In : Type) where
  /-- Pre-keygen stage with `PRG` RO access. -/
  phase1 : ℕ → List Bool → FunctionOracleComp Unit (List Bool)
  /-- Post-keygen stage with state, key material, and `PRG` RO access. -/
  phase2 : List Bool → In → FunctionOracleComp Unit ByteBindClaim
namespace SharedSeedROMAdv
/-- Both stages are uniform strict oracle-PPT. -/
structure IsPPT {In : Type} (encIn : In ↪ List Bool) (A : SharedSeedROMAdv In) : Prop where
  /-- Stage 1 PPT. -/ phase1_ppt : IsOraclePPT encBits A.phase1
  /-- Stage 2 PPT. -/ phase2_ppt :
    IsOraclePPTOn (encProd encBits encIn) encBindClaim (fun ⟨st, x⟩ => A.phase2 st x)
/-- Stage 1 makes at most `Q₁ n` queries to the `PRG` random oracle. -/
def IsPreQueryBounded {In : Type} (A : SharedSeedROMAdv In) (Q₁ : ℕ → ℕ) : Prop :=
  ∀ n hk, hk.length = n → (A.phase1 n hk).IsQueryBounded (Q₁ n)
/-- Every uniform strict oracle-PPT `SharedSeedROMAdv` admits a polynomial pre-keygen bound. -/
theorem IsPPT.exists_preQueryBound {In : Type} {encIn : In ↪ List Bool} {A : SharedSeedROMAdv In}
    (hA : A.IsPPT encIn) : ∃ Q₁ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ A.IsPreQueryBounded Q₁ :=
  let ⟨Q, _, hpoly, hq⟩ := hA.phase1_ppt.exists_computable_queryBound
  ⟨fun n => Q (2 * n), hpoly.comp (by fun_prop), fun n hk hlen => by
    simpa [hlen, two_mul] using (hq n hk).1⟩
end SharedSeedROMAdv
/-- Stage-2 input for shared-seed ROM `LEAK-BIND-K-CT`. -/
abbrev ROMKCTIn := List Bool × LeakBindKCTInput (List Byte)
/-- Stage-2 input for shared-seed ROM `LEAK-BIND-K-PK`. -/
abbrev ROMKPKIn := List Bool × LeakBindKPKInput (List Byte)
section ROMDefs
variable (pq T : ByteKEMFamily) (seedLen : ℕ → ℕ)
/-- Request handler for `prgRandomOracle` at security parameter `n`. -/
noncomputable abbrev prgRO (n : ℕ) : Unit × List Bool → ROCache → ProbComp (List Bool × ROCache) :=
  fun req => prgRandomOracle (seedLen n) ((pq.sizes n).nSeed + (T.sizes n).nSeed) req.2
/-- Run an oracle computation against `prgRO pq T seedLen n` starting from cache `c`. -/
noncomputable abbrev runPRG {α : Type} (p : FunctionOracleComp Unit α) (n : ℕ) (c : ROCache) :
    ProbComp (α × ROCache) := (p.runState (prgRO pq T seedLen n)).run c
/-- Draw one shared-seed hybrid key through `prgRandomOracle`. -/
noncomputable def romSampleKey (n : ℕ) (c : ROCache) :
    ProbComp (Option (List Byte × ByteHybridSK × List Byte) × ROCache) := do
  let seed ← sampleBytes (seedLen n)
  let (bits, c') ← prgRandomOracle (seedLen n) ((pq.sizes n).nSeed + (T.sizes n).nSeed)
    (encByteList seed) c
  return ((expandFromPRGBits pq T n bits).map fun (ek, sk) => (ek, sk, seed), c')
/-- Single-key programmable-`PRG`-ROM keygen for `LEAK-BIND-K-CT`. -/
noncomputable def romKeyGenKCT (n : ℕ) (c : ROCache) :
    ProbComp (Option (ByteHybridSK × LeakBindKCTInput (List Byte)) × ROCache) := do
  let (k?, c') ← romSampleKey pq T seedLen n c
  return (k?.map fun (ek, sk, seed) => (sk, ⟨n, ek, seed⟩), c')
/-- Two-key programmable-`PRG`-ROM keygen for `LEAK-BIND-K-PK`. -/
noncomputable def romKeyGenKPK (n : ℕ) (c : ROCache) :
    ProbComp (Option ((ByteHybridSK × ByteHybridSK) × LeakBindKPKInput (List Byte)) × ROCache) := do
  let (k₁?, c₂) ← romSampleKey pq T seedLen n c
  let (k₂?, c₃) ← romSampleKey pq T seedLen n c₂
  return (k₁?.bind fun (ek₁, sk₁, s₁) => k₂?.map fun (ek₂, sk₂, s₂) =>
    ((sk₁, sk₂), ⟨n, ek₁, s₁, ek₂, s₂⟩), c₃)
/-- Shared programmable-`PRG`-ROM runner feeding into `runBind`. -/
noncomputable def romRun {Cfg In : Type}
    (romKG : ℕ → ROCache → ProbComp (Option (Cfg × In) × ROCache))
    (A : SharedSeedROMAdv (List Bool × In)) (n : ℕ) (hk : List Bool) :
    ProbComp (Option ((Cfg × In) × ByteBindClaim)) := do
  let (st, c₁) ← runPRG pq T seedLen (A.phase1 n hk) n []
  let (k?, c₂) ← romKG n c₁
  match k? with
  | some (cfg, inp) =>
    let (claim, _) ← runPRG pq T seedLen (A.phase2 st (hk, inp)) n c₂
    return some ((cfg, inp), claim)
  | none => return none
/-- Shared-seed `LEAK-BIND-K-CT` game in the **programmable `PRG` ROM** (PR `#130`, §6.4.2). -/
noncomputable abbrev sharedSeedPRGROMLeakBindKCTGame
    (decKDF : ℕ → ByteHybridSK → List Byte → Option (List Byte))
    (H : List Bool → List Bool → List Bool) (A : SharedSeedROMAdv ROMKCTIn) (n : ℕ) :
    ProbComp Bool :=
  runBind (romRun pq T seedLen (romKeyGenKCT pq T seedLen) A) (fun ⟨_, c⟩ => decide (c.ct₁ ≠ c.ct₂))
    (fun n ⟨⟨sk, _⟩, c⟩ => decKDF n sk c.ct₁) (fun n ⟨⟨sk, _⟩, c⟩ => decKDF n sk c.ct₂) H n
/-- Shared-seed `LEAK-BIND-K-PK` game in the **programmable `PRG` ROM** (PR `#130`, §6.4.2). -/
noncomputable abbrev sharedSeedPRGROMLeakBindKPKGame
    (decKDF : ℕ → ByteHybridSK → List Byte → Option (List Byte))
    (H : List Bool → List Bool → List Bool) (A : SharedSeedROMAdv ROMKPKIn) (n : ℕ) :
    ProbComp Bool :=
  runBind (romRun pq T seedLen (romKeyGenKPK pq T seedLen) A)
    (fun ⟨⟨_, inp⟩, _⟩ => decide (inp.ek₁ ≠ inp.ek₂))
    (fun n ⟨⟨⟨sk₁, _⟩, _⟩, c⟩ => decKDF n sk₁ c.ct₁)
    (fun n ⟨⟨⟨_, sk₂⟩, _⟩, c⟩ => decKDF n sk₂ c.ct₂) H n
/-- Explicit programmable-`PRG`-ROM reduction to `pq.LeakBindKCT`. -/
noncomputable def sharedSeedROMKCTToPQ (A : SharedSeedROMAdv ROMKCTIn) :
    LeakBindKCTInput (List Byte) → ProbComp ByteBindClaim := fun inp => do
  let n := inp.secParam
  let hk ← BitString.sampleList n
  let (st, c₁) ← runPRG pq T seedLen (A.phase1 n hk) n []
  let seed ← sampleBytes (seedLen n)
  let sT ← sampleBytes (T.sizes n).nSeed
  match (T.kem n).deriveKeyPair sT with
  | some (ekT, _) =>
    let (claim, _) ← runPRG pq T seedLen
      (A.phase2 st (hk, ⟨n, encodeHybridPublicKeyBytes ⟨inp.ek, ekT⟩, seed⟩)) n
      ((encByteList seed, encByteList (inp.dk ++ sT)) :: c₁)
    return pqCTPair pq T n claim
  | none => return ⟨[], []⟩
/-- Explicit programmable-`PRG`-ROM reduction to `pq.LeakBindKPK`. -/
noncomputable def sharedSeedROMKPKToPQ (A : SharedSeedROMAdv ROMKPKIn) :
    LeakBindKPKInput (List Byte) → ProbComp ByteBindClaim := fun inp => do
  let n := inp.secParam
  let hk ← BitString.sampleList n
  let (st, c₁) ← runPRG pq T seedLen (A.phase1 n hk) n []
  let seed₁ ← sampleBytes (seedLen n)
  let seed₂ ← sampleBytes (seedLen n)
  let sT₁ ← sampleBytes (T.sizes n).nSeed
  let sT₂ ← sampleBytes (T.sizes n).nSeed
  match (T.kem n).deriveKeyPair sT₁, (T.kem n).deriveKeyPair sT₂ with
  | some (ekT₁, _), some (ekT₂, _) =>
    let (claim, _) ← runPRG pq T seedLen
      (A.phase2 st (hk, ⟨n, encodeHybridPublicKeyBytes ⟨inp.ek₁, ekT₁⟩, seed₁,
        encodeHybridPublicKeyBytes ⟨inp.ek₂, ekT₂⟩, seed₂⟩)) n
      ((encByteList seed₂, encByteList (inp.dk₂ ++ sT₂)) ::
        (encByteList seed₁, encByteList (inp.dk₁ ++ sT₁)) :: c₁)
    return pqCTPair pq T n claim
  | _, _ => return ⟨[], []⟩
end ROMDefs
section SharedSeedROMProofs
variable {pq T : ByteKEMFamily} {grp : ByteNominalGroupFamily} {seedLen Q₁ : ℕ → ℕ}
  {H : List Bool → List Bool → List Bool} {label : ℕ → List Byte}
section ROMPPT
variable (hPQ : pq.Efficient) (hT : T.Efficient)
  (hSeed : ComputableInPolyTime seedLen encUnary encUnary)
include hPQ hT hSeed
private theorem isPPT_prgRO {α : Type} {eA : α ↪ List Bool} {sec : α → ℕ}
    {q : α → List Bool} {c : α → ROCache} (hs : ComputableInPolyTime sec eA encUnary)
    (hq : ComputableInPolyTime q eA encBits) (hc : ComputableInPolyTime c eA encROCache) :
    IsPPTOn eA (encProd encBits encROCache) (fun a => prgRandomOracle (seedLen (sec a))
      ((pq.sizes (sec a)).nSeed + (T.sizes (sec a)).nSeed) (q a) (c a)) := by
  have ⟨_, _⟩ := (⟨hPQ.nSeed_poly, hT.nSeed_poly⟩ : _ ∧ _)
  exact isPPTOn_cachedSamplerOracle (valid := fun a x => x.length == 8 * seedLen (sec a))
    (sampleReply := fun a => BitString.sampleList
      (8 * ((pq.sizes (sec a)).nSeed + (T.sizes (sec a)).nSeed)))
    (by polytime) (by realize_ppt) hq hc
private theorem isPPTOn_runPrgRO {Caller α β : Type} {input : Caller ↪ List Bool}
    {source : α ↪ List Bool} {output : β ↪ List Bool} {sec : Caller → ℕ}
    {program : α → FunctionOracleComp Unit β} {prepare : Caller → α} {initCache : Caller → ROCache}
    (hprogram : IsOraclePPTOn source output program)
    (hsec : ComputableInPolyTime sec input encUnary)
    (hprepare : ComputableInPolyTime prepare input source)
    (hinit : ComputableInPolyTime initCache input encROCache) :
    IsPPTOn input (encProd output encROCache)
      (fun a => runPRG pq T seedLen (program (prepare a)) (sec a) (initCache a)) := by
  have ⟨_, _⟩ := (⟨hPQ.nSeed_poly, hT.nSeed_poly⟩ : _ ∧ _)
  obtain ⟨cS, dS, hlenS⟩ := (show IsPPTOn input encBits (fun a => BitString.sampleList
    (8 * ((pq.sizes (sec a)).nSeed + (T.sizes (sec a)).nSeed))) by realize_ppt).length_le
  refine hprogram.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum Unit)
    (entryEncoding := encProd encBits encBits)
    (entryBound := fun a q => 2 * q.length + cS * ((input a).length + 1) ^ dS + 1) hprepare
    (isPPT_prgRO hPQ hT hSeed (sec := fun p : Caller × (Unit × List Bool) × ROCache => sec p.1)
      (q := fun p => p.2.1.2) (c := fun p => p.2.2) (by polytime) (by polytime) (by polytime))
    hinit (by growth_poly) fun a req cache res hres => ?_
  unfold prgRO prgRandomOracle cachedSamplerOracle at hres
  split_ifs at hres with hq
  · rw [ProbComp.eval_memoize, RandomOracle.mem_support_memoize_iff] at hres
    exact hres.elim (fun h => Or.inl h.2) fun ⟨_, hval, heq⟩ =>
      Or.inr ⟨(req.2, res.1), heq, by have h := hlenS a res.1 hval; enc_len at h ⊢⟩
  · exact Or.inl (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).mp hres))
private theorem isPPT_p1 {p1 : ℕ → List Bool → FunctionOracleComp Unit (List Bool)}
    (hp1 : IsOraclePPT encBits p1) : IsPPTOn (encProd encUnary encBits) (encProd encBits encROCache)
      (fun p : ℕ × List Bool => runPRG pq T seedLen (p1 p.1 p.2) p.1 []) :=
  isPPTOn_runPrgRO hPQ hT hSeed (program := fun p : ℕ × List Bool => p1 p.1 p.2) (sec := Prod.fst)
    (prepare := id) (initCache := fun _ => []) hp1 (by polytime) (by polytime) (by polytime)
private theorem isPPT_p2 {In : Type} {encIn : In ↪ List Bool}
    {p2 : List Bool → In → FunctionOracleComp Unit ByteBindClaim}
    (hp2 : IsOraclePPTOn (encProd encBits encIn) encBindClaim (fun ⟨st, x⟩ => p2 st x)) :
    IsPPTOn (encProd encUnary (encProd (encProd encBits encIn) encROCache))
      (encProd encBindClaim encROCache) (fun p : ℕ × (List Bool × In) × ROCache =>
        runPRG pq T seedLen (p2 p.2.1.1 p.2.1.2) p.1 p.2.2) :=
  isPPTOn_runPrgRO hPQ hT hSeed (sec := Prod.fst) (prepare := fun p => p.2.1)
    (input := encProd encUnary (encProd (encProd encBits encIn) encROCache))
    (initCache := fun p => p.2.2) hp2 (by polytime) (by polytime) (by polytime)
private theorem isPPTOn_romSampleKey : IsPPTOn (encProd encUnary encROCache)
    (encProd (encSilentOption (encProd encByteList (encProd encHybridSK encByteList))) encROCache)
    (fun p : ℕ × ROCache => romSampleKey pq T seedLen p.1 p.2) := by
  have ⟨_, _⟩ := And.intro (isPPT_prgRO hPQ hT hSeed (sec := fun p : ℕ × List Bool × ROCache => p.1)
    (eA := encProd encUnary (encProd encBits encROCache)) (q := fun p => p.2.1)
    (c := fun p => p.2.2) (by polytime) (by polytime) (by polytime)) (poly_expandFromPRGBits hPQ hT)
  realize_ppt [romSampleKey]
/-- Uniform strict-PPT certificate for `sharedSeedROMKCTToPQ`. -/
theorem isPPTOn_sharedSeedROMKCTToPQ {A : SharedSeedROMAdv ROMKCTIn}
    (hA : A.IsPPT (encKeyedKCTIn encByteList)) : IsPPTOn (encKCTIn (List Byte) encByteList)
      encBindClaim (sharedSeedROMKCTToPQ pq T seedLen A) := by
  have ⟨_, _, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨hPQ.nCT_poly, hT.nCT_poly, hT.nSeed_poly,
    hT.deriveKeyPair_poly, isPPT_p1 hPQ hT hSeed hA.phase1_ppt, isPPT_p2 hPQ hT hSeed hA.phase2_ppt⟩
  realize_ppt [sharedSeedROMKCTToPQ, encodeHybridPublicKeyBytes, pqCTPair, splitBytes]
/-- Uniform strict-PPT certificate for `sharedSeedROMKPKToPQ`. -/
theorem isPPTOn_sharedSeedROMKPKToPQ {A : SharedSeedROMAdv ROMKPKIn}
    (hA : A.IsPPT (encKeyedKPKIn encByteList)) : IsPPTOn (encKPKIn (List Byte) encByteList)
      encBindClaim (sharedSeedROMKPKToPQ pq T seedLen A) := by
  have ⟨_, _, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨hPQ.nCT_poly, hT.nCT_poly, hT.nSeed_poly,
    hT.deriveKeyPair_poly, isPPT_p1 hPQ hT hSeed hA.phase1_ppt, isPPT_p2 hPQ hT hSeed hA.phase2_ppt⟩
  realize_ppt [sharedSeedROMKPKToPQ, encodeHybridPublicKeyBytes, pqCTPair, splitBytes]
private theorem isPPT_romBindToCR {Cfg In : Type} {encCfg : Cfg ↪ List Bool}
    {encIn : In ↪ List Bool} {romKG : ℕ → ROCache → ProbComp (Option (Cfg × In) × ROCache)}
    {A : SharedSeedROMAdv (List Bool × In)} {get₁ get₂ : Cfg → ByteHybridSK}
    (hKG : IsPPTOn (encProd encUnary encROCache)
      (encProd (encSilentOption (encProd encCfg encIn)) encROCache) (fun p => romKG p.1 p.2))
    (hA : A.IsPPT (encProd encBits encIn)) (hL : ComputableInPolyTime label encUnary encByteList)
    (hg₁ : ComputableInPolyTime get₁ encCfg encHybridSK)
    (hg₂ : ComputableInPolyTime get₂ encCfg encHybridSK) :
    IsPPT (encProd encBits encBits) (bindToCR (romRun pq T seedLen romKG A)
      (fun n ⟨⟨c, _⟩, cl⟩ => c2priExpandedDecKDF pq T label n (get₁ c) cl.ct₁)
      (fun n ⟨⟨c, _⟩, cl⟩ => c2priExpandedDecKDF pq T label n (get₂ c) cl.ct₂)) := by
  have ⟨_, _, hD⟩ : _ ∧ _ ∧ _ := ⟨isPPT_p1 hPQ hT hSeed hA.phase1_ppt,
    isPPT_p2 hPQ hT hSeed hA.phase2_ppt, poly_c2priExpandedDecKDF hPQ hT hL⟩
  refine isPPT_bindToCR (encCfg := encProd (encProd encCfg encIn) encBindClaim)
    (by realize_ppt [romRun]) ?_ ?_
  · exact hD.comp (g := fun p : ℕ × (Cfg × In) × ByteBindClaim => (p.1, get₁ p.2.1.1, p.2.2.ct₁))
      (by polytime)
  · exact hD.comp (g := fun p : ℕ × (Cfg × In) × ByteBindClaim => (p.1, get₂ p.2.1.1, p.2.2.ct₂))
      (by polytime)
end ROMPPT
private theorem prgRandomOracle_miss {sL outLen : ℕ} {seed : List Byte} {cache : ROCache}
    (hlen : seed.length = sL) (hmiss : cache.lookup (encByteList seed) = none) :
    ProbComp.eval (prgRandomOracle sL outLen (encByteList seed) cache) =
      (BitString.uniformList (8 * outLen)).map fun v => (v, (encByteList seed, v) :: cache) := by
  have hv : ((encByteList seed).length == 8 * sL) = true := by simp [length_encByteList, hlen]
  simp only [prgRandomOracle, eval_cachedSamplerOracle, cachedDistOracle, hv, ↓reduceIte,
    Cslib.memoize, hmiss, BitString.eval_sampleList, PMF.map]
  rfl
private theorem prgRandomOracle_hit_same {sL outLen : ℕ} {seed : List Byte} {cache c' : ROCache}
    {v : List Bool} (hlen : seed.length = sL)
    (hmem : (v, c') ∈
      (ProbComp.eval (prgRandomOracle sL outLen (encByteList seed) cache)).support) :
    ProbComp.eval (prgRandomOracle sL outLen (encByteList seed) c') = PMF.pure (v, c') := by
  have hv : ((encByteList seed).length == 8 * sL) = true := by simp [length_encByteList, hlen]
  simp only [prgRandomOracle, eval_cachedSamplerOracle, cachedDistOracle, hv, ↓reduceIte] at hmem ⊢
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hmem with ⟨hl, hc⟩ | ⟨_, _, hc⟩
  · simp [show c' = cache from hc, Cslib.memoize, hl]
  · simp [show c' = (encByteList seed, v) :: cache from hc, Cslib.memoize]
private theorem eval_prgRO_miss_bind {α : Type} {n : ℕ} {seed : List Byte} {cache : ROCache}
    (hlen : seed.length = seedLen n) (hmiss : cache.lookup (encByteList seed) = none)
    (f : List Bool × ROCache → PMF α) :
    (ProbComp.eval (prgRandomOracle (seedLen n) ((pq.sizes n).nSeed + (T.sizes n).nSeed)
      (encByteList seed) cache)).bind f =
      (ProbComp.eval (sampleBytes (pq.sizes n).nSeed)).bind fun sP =>
      (ProbComp.eval (sampleBytes (T.sizes n).nSeed)).bind fun sT =>
        f (encByteList (sP ++ sT), (encByteList seed, encByteList (sP ++ sT)) :: cache) := by
  rw [prgRandomOracle_miss hlen hmiss, PMF.bind_map, Nat.mul_add, BitString.uniformList_add,
    PMF.bind_bind, ← map_encByteList_sampleBytes (pq.sizes n).nSeed,
    ← map_encByteList_sampleBytes (T.sizes n).nSeed, PMF.bind_map]
  exact PMF.bind_congr_on_support _ _ _ fun _ _ => by
    simp only [Function.comp_def, PMF.map_comp, PMF.bind_map, encByteList_append]
private theorem expandFromPRGBits_append {n : ℕ} {sP sT : List Byte}
    (hP : sP.length = (pq.sizes n).nSeed) (hT : sT.length = (T.sizes n).nSeed) :
    expandFromPRGBits pq T n (encByteList (sP ++ sT)) =
      ((pq.kem n).deriveKeyPair sP).bind fun pqk => ((T.kem n).deriveKeyPair sT).map fun tk =>
        (encodeHybridPublicKeyBytes ⟨pqk.1, tk.1⟩, ⟨pqk.2, tk.2, pqk.1, tk.1⟩) := by
  simp only [expandFromPRGBits, Decoder.byteList_decode_enc, splitBytes_append hP hT,
    Option.bind_some]
private theorem sampleBytes_miss_le {m Q : ℕ} {c : ℝ≥0∞} (cache : ROCache) (hlen : cache.length ≤ Q)
    (f g : List Byte → Game)
    (hagree : ∀ s, s.length = m → cache.lookup (encByteList s) = none → f s true ≤ g s true + c) :
    ((ProbComp.eval (sampleBytes m)).bind f) true ≤ ((ProbComp.eval (sampleBytes m)).bind g) true +
      c + ((Q : ℝ≥0) / (2 : ℝ≥0) ^ (8 * m) : ℝ≥0) := by
  let μ := ProbComp.eval (sampleBytes m)
  let hit : Set (List Byte) := {s | (cache.lookup (encByteList s)).isSome}
  have h1 : (μ.bind f) true ≤ (μ.bind g) true + c + μ.toOuterMeasure hit := by
    have hmul : c = ∑' s, μ s * c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [PMF.bind_apply, PMF.bind_apply, PMF.toOuterMeasure_apply, hmul, ← tsum_add, ← tsum_add]
    refine tsum_le_tsum fun s => ?_
    by_cases hs : s ∈ μ.support
    · by_cases hhit : s ∈ hit
      · rw [Set.indicator_of_mem hhit]
        exact (mul_le_mul_right (PMF.coe_le_one _ _) _).trans
          ((mul_one (μ s)).symm ▸ le_add_of_nonneg_left zero_le)
      · rw [Set.indicator_of_notMem hhit, add_zero, ← mul_add]
        exact mul_le_mul_right (hagree s (length_of_mem_support_sampleBytes hs)
          (Option.not_isSome_iff_eq_none.mp hhit)) _
    · simp [(PMF.apply_eq_zero_iff μ s).mpr hs]
  have hout : μ.toOuterMeasure hit ≤ (cache.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ (8 * m)) := by
    rw [show μ.toOuterMeasure hit = (μ.map encByteList).toOuterMeasure {w | (cache.lookup w).isSome}
      from (PMF.toOuterMeasure_map_apply encByteList μ {w | (cache.lookup w).isSome}).symm,
      map_encByteList_sampleBytes]
    exact BitString.toOuterMeasure_lookup_uniformList_le (8 * m) cache
  refine h1.trans (add_le_add le_rfl (hout.trans ?_))
  rw [ENNReal.coe_div (pow_ne_zero _ (by norm_num)), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat, div_eq_mul_inv, div_eq_mul_inv, one_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr hlen) _
private theorem mem_support_romSampleKey {n : ℕ} {c₀ c' : ROCache} {ek s : List Byte}
    {sk : ByteHybridSK}
    (hs : (some (ek, sk, s), c') ∈ (ProbComp.eval (romSampleKey pq T seedLen n c₀)).support) :
    ek = encodeHybridPublicKeyBytes sk.publicKey := by
  supp_cases hs [romSampleKey] with ⟨_, _, _, _, hres⟩
  obtain ⟨⟨_, _⟩, hE, hpair⟩ := Option.map_eq_some_iff.mp hres.1.symm
  obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj hpair
  simp only [expandFromPRGBits, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
  obtain ⟨_, _, _, _, _, _, hEq⟩ := hE
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  rfl
private theorem mem_support_romKeyGenKPK {n : ℕ} {hk : List Bool} {A : SharedSeedROMAdv ROMKPKIn}
    {sk₁ sk₂ : ByteHybridSK} {inp : LeakBindKPKInput (List Byte)} {c : ByteBindClaim}
    (h : some (((sk₁, sk₂), inp), c) ∈
      (ProbComp.eval (romRun pq T seedLen (romKeyGenKPK pq T seedLen) A n hk)).support) :
    inp.ek₁ = encodeHybridPublicKeyBytes sk₁.publicKey ∧
      inp.ek₂ = encodeHybridPublicKeyBytes sk₂.publicKey := by
  supp_cases h [romRun] with ⟨_, _, ⟨k?, _⟩, hkg, hrest⟩
  rcases k? with _ | ⟨⟨_, _⟩, _⟩
  · simp at hrest
  supp_cases hrest with ⟨_, _, hres⟩
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := Option.some.inj hres
  supp_cases hkg [romKeyGenKPK] with ⟨⟨_, _⟩, hk₁, ⟨_, _⟩, hk₂, hres'⟩
  obtain ⟨⟨_, _, _⟩, rfl, h2⟩ := Option.bind_eq_some_iff.mp hres'.1.symm
  obtain ⟨⟨_, _, _⟩, rfl, hmk⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj hmk
  exact ⟨mem_support_romSampleKey hk₁, mem_support_romSampleKey hk₂⟩
private noncomputable def progROKCT (pq T : ByteKEMFamily) (seedLen : ℕ → ℕ)
    (A : SharedSeedROMAdv ROMKCTIn) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let (st, c₁) ← runPRG pq T seedLen (A.phase1 n hk) n []
  let seed ← sampleBytes (seedLen n)
  let sP ← sampleBytes (pq.sizes n).nSeed
  let sT ← sampleBytes (T.sizes n).nSeed
  match (pq.kem n).deriveKeyPair sP, (T.kem n).deriveKeyPair sT with
  | some (ekP, dkP), some (ekT, _) =>
    let (claim, _) ← runPRG pq T seedLen
      (A.phase2 st (hk, ⟨n, encodeHybridPublicKeyBytes ⟨ekP, ekT⟩, seed⟩)) n
      ((encByteList seed, encByteList (sP ++ sT)) :: c₁)
    return isLeakBindKCTWin (pq.kem n) dkP (pqCTPair pq T n claim)
  | _, _ => return false
private noncomputable def progROKPK (pq T : ByteKEMFamily) (seedLen : ℕ → ℕ)
    (A : SharedSeedROMAdv ROMKPKIn) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let (st, c₁) ← runPRG pq T seedLen (A.phase1 n hk) n []
  let seed₁ ← sampleBytes (seedLen n)
  let seed₂ ← sampleBytes (seedLen n)
  let sP₁ ← sampleBytes (pq.sizes n).nSeed
  let sT₁ ← sampleBytes (T.sizes n).nSeed
  let sP₂ ← sampleBytes (pq.sizes n).nSeed
  let sT₂ ← sampleBytes (T.sizes n).nSeed
  match (pq.kem n).deriveKeyPair sP₁, (T.kem n).deriveKeyPair sT₁,
      (pq.kem n).deriveKeyPair sP₂, (T.kem n).deriveKeyPair sT₂ with
  | some (ekP₁, dkP₁), some (ekT₁, _), some (ekP₂, dkP₂), some (ekT₂, _) =>
    let (claim, _) ← runPRG pq T seedLen
      (A.phase2 st (hk, ⟨n, encodeHybridPublicKeyBytes ⟨ekP₁, ekT₁⟩, seed₁,
        encodeHybridPublicKeyBytes ⟨ekP₂, ekT₂⟩, seed₂⟩)) n
      ((encByteList seed₂, encByteList (sP₂ ++ sT₂)) ::
        (encByteList seed₁, encByteList (sP₁ ++ sT₁)) :: c₁)
    return isLeakBindKPKWin (pq.kem n) ekP₁ ekP₂ dkP₁ dkP₂ (pqCTPair pq T n claim)
  | _, _, _, _ => return false
private theorem prgRO_cache_le {In : Type} {A : SharedSeedROMAdv In} {n : ℕ} {hk : List Bool}
    {stc : List Bool × ROCache} (hQ : A.IsPreQueryBounded Q₁)
    (hhk : hk ∈ (ProbComp.eval (BitString.sampleList n)).support)
    (hm : stc ∈ (ProbComp.eval (runPRG pq T seedLen (A.phase1 n hk) n [])).support) :
    stc.2.length ≤ Q₁ n := by
  unfold runPRG prgRO prgRandomOracle at hm
  exact length_le_of_mem_runState_cachedSamplerOracle
    (hQ n hk (BitString.length_of_mem_support_uniformList (by simpa using hhk))) hm
/-- **Concrete programmable-`PRG`-ROM `LEAK-BIND-K-CT` bound** (PR `#130`, §6.4.2). -/
theorem succProbability_sharedSeedPRGROMLeakBindKCTGame_le {n : ℕ}
    (hPQWF : pq.WellFormed) (hPQSeed : pq.IsSeedKeyed) (hTWF : T.DecapsWellFormed)
    {A : SharedSeedROMAdv ROMKCTIn} (hQ : A.IsPreQueryBounded Q₁) :
    let dec := c2priExpandedDecKDF pq T label
    Experiment.succProbability (sharedSeedPRGROMLeakBindKCTGame pq T seedLen dec H A n) ≤
      Experiment.succProbability (collisionGame H (fun _ _ => true)
        (bindToCR (romRun pq T seedLen (romKeyGenKCT pq T seedLen) A)
          (fun n ⟨⟨sk, _⟩, c⟩ => dec n sk c.ct₁) (fun n ⟨⟨sk, _⟩, c⟩ => dec n sk c.ct₂)) n) +
      Experiment.succProbability (leakBindKCTGame pq (sharedSeedROMKCTToPQ pq T seedLen A) n) +
      (Q₁ n : ℝ≥0) / (2 : ℝ≥0) ^ (8 * seedLen n) := by
  intro dec
  apply succProbability_le_add_const
  refine (runBind_le_add (romRun pq T seedLen (romKeyGenKCT pq T seedLen) A)
    (fun ⟨_, c⟩ => decide (c.ct₁ ≠ c.ct₂))
    (fun p => isLeakBindKCTWin (pq.kem n) p.1.1.skPQ (pqCTPair pq T n p.2))
    (fun n ⟨⟨sk, _⟩, c⟩ => dec n sk c.ct₁) (fun n ⟨⟨sk, _⟩, c⟩ => dec n sk c.ct₂)
    fun _ ⟨⟨_, _⟩, _⟩ _ hs _ _ h₁ h₂ heq =>
      c2pri_eq_implies_pq_kct hPQWF hTWF (decide_eq_true_eq.mp hs) h₁ (heq ▸ h₂)).trans ?_
  have hprog : ProbComp.eval (leakBindKCTGame pq (sharedSeedROMKCTToPQ pq T seedLen A) n) =
      ProbComp.eval (progROKCT pq T seedLen A n) := by
    simp only [leakBindKCTGame, sharedSeedROMKCTToPQ, progROKCT, ProbComp.eval_bind, hPQSeed.1 n,
      PMF.bind_bind]
    symm
    pmf_swap with sP
    cases hdP : (pq.kem n).deriveKeyPair sP with | none => simp [PMF.bind_const] | some p =>
    simp only [Option.map_some, PMF.pure_bind]
    pmf_swap with hk stc₁ seed sT
    cases (T.kem n).deriveKeyPair sT with | none => simp [isLeakBindKCTWin] | some t =>
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    exact PMF.bind_congr_on_support _ _ _ fun _ _ => by
      simp only [isLeakBindKCTWin, hPQSeed.2 n sP p.1 p.2 _ hdP]
  rw [add_assoc, hprog]
  refine add_le_add le_rfl ?_
  simp only [romRun, romKeyGenKCT, romSampleKey, progROKCT, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_le_add_const_on_support _ true fun hk hhk =>
    PMF.bind_apply_le_add_const_on_support _ true fun stc₁ hstc₁ => by
      simpa only [add_zero] using sampleBytes_miss_le (c := 0) stc₁.2 (prgRO_cache_le hQ hhk hstc₁)
        _ _ fun seed hlen hmiss => by
          rw [add_zero, eval_prgRO_miss_bind hlen hmiss]
          refine le_of_eq (congrArg (fun μ : PMF Bool => μ true)
            (PMF.bind_congr_on_support _ _ _ fun sP hsP =>
              PMF.bind_congr_on_support _ _ _ fun sT hsT => ?_))
          rw [expandFromPRGBits_append (length_of_mem_support_sampleBytes hsP)
            (length_of_mem_support_sampleBytes hsT)]
          cases (pq.kem n).deriveKeyPair sP <;> cases (T.kem n).deriveKeyPair sT <;>
            simp [PMF.map, Function.comp_def]
private theorem eval_progROKPK_le (hPQSeed : pq.IsSeedKeyed) (A : SharedSeedROMAdv ROMKPKIn)
    (n : ℕ) : (ProbComp.eval (progROKPK pq T seedLen A n)) true ≤
      (ProbComp.eval (leakBindKPKGame pq (sharedSeedROMKPKToPQ pq T seedLen A) n)) true := by
  simp only [progROKPK, leakBindKPKGame, sharedSeedROMKPKToPQ, ProbComp.eval_bind, hPQSeed.1 n,
    PMF.bind_bind, PMF.pure_bind]
  pmf_hoist (ProbComp.eval (sampleBytes (pq.sizes n).nSeed))
  let M {α} {μ : PMF α} {f g} := @PMF.bind_apply_mono_on_support α Bool μ f g true
  refine M fun sP₁ _ => M fun sP₂ _ => ?_
  cases hd₁ : (pq.kem n).deriveKeyPair sP₁ with | none => simp [PMF.bind_const] | some p₁ =>
  cases hd₂ : (pq.kem n).deriveKeyPair sP₂ with | none => simp [PMF.bind_const] | some p₂ =>
  simp only [Option.map_some, ProbComp.eval_bind, PMF.bind_bind]
  exact M fun _ _ => M fun _ _ => M fun _ _ => M fun _ _ => M fun sT₁ _ => M fun sT₂ _ => by
    cases (T.kem n).deriveKeyPair sT₁ <;> cases (T.kem n).deriveKeyPair sT₂ <;>
      simp [isLeakBindKPKWin, hPQSeed.2 n _ _ _ _ hd₁, hPQSeed.2 n _ _ _ _ hd₂, ProbComp.eval_pure]
/-- **Concrete programmable-`PRG`-ROM `LEAK-BIND-K-PK` bound** (PR `#130`, §6.4.2). -/
theorem succProbability_sharedSeedPRGROMLeakBindKPKGame_le {n : ℕ}
    (hPQWF : pq.WellFormed) (hPQSeed : pq.IsSeedKeyed) (hTWF : T.DecapsWellFormed)
    {A : SharedSeedROMAdv ROMKPKIn} (hQ : A.IsPreQueryBounded Q₁) :
    let dec := c2priExpandedDecKDF pq T label
    Experiment.succProbability (sharedSeedPRGROMLeakBindKPKGame pq T seedLen dec H A n) ≤
      Experiment.succProbability (collisionGame H (fun _ _ => true)
        (bindToCR (romRun pq T seedLen (romKeyGenKPK pq T seedLen) A)
          (fun n ⟨⟨⟨sk₁, _⟩, _⟩, c⟩ => dec n sk₁ c.ct₁)
          (fun n ⟨⟨⟨_, sk₂⟩, _⟩, c⟩ => dec n sk₂ c.ct₂)) n) +
      Experiment.succProbability (leakBindKPKGame pq (sharedSeedROMKPKToPQ pq T seedLen A) n) +
      (2 * Q₁ n : ℝ≥0) / (2 : ℝ≥0) ^ (8 * seedLen n) := by
  intro dec
  apply succProbability_le_add_const
  refine (runBind_le_add (romRun pq T seedLen (romKeyGenKPK pq T seedLen) A)
    (fun ⟨⟨_, inp⟩, _⟩ => decide (inp.ek₁ ≠ inp.ek₂))
    (fun p => isLeakBindKPKWin (pq.kem n) p.1.1.1.pkPQ p.1.1.2.pkPQ p.1.1.1.skPQ p.1.1.2.skPQ
      (pqCTPair pq T n p.2))
    (fun n ⟨⟨⟨sk₁, _⟩, _⟩, c⟩ => dec n sk₁ c.ct₁) (fun n ⟨⟨⟨_, sk₂⟩, _⟩, c⟩ => dec n sk₂ c.ct₂)
    fun _ ⟨⟨⟨_, _⟩, _⟩, _⟩ hrun hs _ _ h₁ h₂ heq =>
      let ⟨he₁, he₂⟩ := mem_support_romKeyGenKPK hrun
      c2pri_eq_implies_pq_kpk hPQWF hTWF he₁ he₂ (decide_eq_true_eq.mp hs) h₁ (heq ▸ h₂)).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl <| le_trans ?_ (add_le_add (eval_progROKPK_le hPQSeed A n) le_rfl)
  simp only [romRun, romKeyGenKPK, romSampleKey, progROKPK, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_le_add_const_on_support _ true fun hk hhk =>
    PMF.bind_apply_le_add_const_on_support _ true fun stc₁ hstc₁ => ?_
  have hlen : stc₁.2.length ≤ Q₁ n := prgRO_cache_le hQ hhk hstc₁
  have h2ε : (((Q₁ n : ℝ≥0) / (2 : ℝ≥0) ^ (8 * seedLen n) : ℝ≥0) : ℝ≥0∞) +
      (((Q₁ n : ℝ≥0) / (2 : ℝ≥0) ^ (8 * seedLen n) : ℝ≥0) : ℝ≥0∞) =
      (((2 * Q₁ n : ℝ≥0) / (2 : ℝ≥0) ^ (8 * seedLen n) : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_add ..).symm.trans (congrArg ENNReal.ofNNReal (by ring))
  rw [← h2ε, ← add_assoc]
  conv_lhs => arg 1; arg 2; ext s₁; rw [PMF.bind_comm]
  let C {α β : Type} {p : PMF α} {f g : α → PMF β} := PMF.bind_congr_on_support p f g
  refine sampleBytes_miss_le (c := (((Q₁ n : ℝ≥0) / (2 : ℝ≥0) ^ (8 * seedLen n) : ℝ≥0) : ℝ≥0∞))
    stc₁.2 hlen _ _ fun s₁ hl₁ hm₁ => ?_
  simpa only [add_zero] using sampleBytes_miss_le (c := 0) stc₁.2 hlen _ _ fun s₂ hl₂ hm₂ => by
    rw [add_zero]
    by_cases heq : s₁ = s₂
    · subst heq
      refine le_trans (le_of_eq (congrArg (fun μ : PMF Bool => μ true)
        ((C fun pc₂ hpc₂ => by
          rw [prgRandomOracle_hit_same hl₁ hpc₂, PMF.pure_bind]
          cases expandFromPRGBits pq T n pc₂.1 <;>
            simp [isLeakBindKPKWin, PMF.map, Function.comp_def, PMF.bind_const]).trans
          (PMF.bind_const _ (PMF.pure false))))) (by simp)
    · have hne' : encByteList s₂ ≠ encByteList s₁ := fun h => heq (encByteList.injective h).symm
      rw [eval_prgRO_miss_bind hl₁ hm₁]
      refine le_of_eq (congrArg (fun μ : PMF Bool => μ true)
        (C fun sP₁ hsP₁ => C fun sT₁ hsT₁ => ?_))
      have hm₂' : ((encByteList s₁, encByteList (sP₁ ++ sT₁)) :: stc₁.2).lookup (encByteList s₂) =
          none := by simp [List.lookup, beq_false_of_ne hne', hm₂]
      rw [eval_prgRO_miss_bind hl₂ hm₂']
      refine C fun sP₂ hsP₂ => C fun sT₂ hsT₂ => ?_
      rw [expandFromPRGBits_append (length_of_mem_support_sampleBytes hsP₁)
          (length_of_mem_support_sampleBytes hsT₁),
        expandFromPRGBits_append (length_of_mem_support_sampleBytes hsP₂)
          (length_of_mem_support_sampleBytes hsT₂)]
      cases (pq.kem n).deriveKeyPair sP₁ <;> cases (T.kem n).deriveKeyPair sT₁ <;>
        cases (pq.kem n).deriveKeyPair sP₂ <;> cases (T.kem n).deriveKeyPair sT₂ <;>
        simp [PMF.map, Function.comp_def]
section ROMTheorems
variable (hCR : CollisionResistant H) (hPQWF : pq.WellFormed) (hPQSeed : pq.IsSeedKeyed)
  (hPQE : pq.Efficient) (hSeed : ComputableInPolyTime seedLen encUnary encUnary)
  (hSeedLen : ∀ n, n ≤ 8 * seedLen n) (hLabel : ComputableInPolyTime label encUnary encByteList)
include hCR hPQWF hPQSeed hPQE hSeed hSeedLen hLabel
/-- **Programmable-`PRG`-ROM shared-seed CK `LEAK-BIND-K-CT`** (PR `#130`, §6.4.2; `PRG` ROM). -/
theorem ckSharedSeed_prgROM_leakBindKCT (hPQBind : pq.LeakBindKCT)
    (hTWF : T.DecapsWellFormed) (hTE : T.Efficient) (A : SharedSeedROMAdv ROMKCTIn)
    (hA : A.IsPPT (encKeyedKCTIn encByteList)) :
    Negligible fun n => Experiment.succProbability (sharedSeedPRGROMLeakBindKCTGame pq T seedLen
      (c2priExpandedDecKDF pq T label) H A n) := by
  obtain ⟨Q₁, hQPoly, hQB⟩ := hA.exists_preQueryBound
  have _ := isPPTOn_romSampleKey hPQE hTE hSeed
  have hNegCR := hCR.negligible _ (isPPT_romBindToCR hPQE hTE hSeed (encCfg := encHybridSK)
    (romKG := romKeyGenKCT pq T seedLen) (get₁ := id) (get₂ := id)
    (by realize_ppt [romKeyGenKCT]) hA hLabel (by polytime) (by polytime))
  have hNegPQ := hPQBind _ (isPPTOn_sharedSeedROMKCTToPQ hPQE hTE hSeed hA)
  have hNegRO := negligible_inv_two_pow_of_le hSeedLen
  negligible using
    fun n => succProbability_sharedSeedPRGROMLeakBindKCTGame_le hPQWF hPQSeed hTWF hQB
/-- **Programmable-`PRG`-ROM shared-seed CK `LEAK-BIND-K-PK`** (PR `#130`, §6.4.2; `PRG` ROM). -/
theorem ckSharedSeed_prgROM_leakBindKPK (hPQBind : pq.LeakBindKPK)
    (hTWF : T.DecapsWellFormed) (hTE : T.Efficient) (A : SharedSeedROMAdv ROMKPKIn)
    (hA : A.IsPPT (encKeyedKPKIn encByteList)) :
    Negligible fun n => Experiment.succProbability (sharedSeedPRGROMLeakBindKPKGame pq T seedLen
      (c2priExpandedDecKDF pq T label) H A n) := by
  obtain ⟨Q₁, hQPoly, hQB⟩ := hA.exists_preQueryBound
  have _ := isPPTOn_romSampleKey hPQE hTE hSeed
  have hNegCR := hCR.negligible _ (isPPT_romBindToCR hPQE hTE hSeed
    (encCfg := encProd encHybridSK encHybridSK) (romKG := romKeyGenKPK pq T seedLen)
    (get₁ := Prod.fst) (get₂ := Prod.snd) (by realize_ppt [romKeyGenKPK])
    hA hLabel (by polytime) (by polytime))
  have hNegPQ := hPQBind _ (isPPTOn_sharedSeedROMKPKToPQ hPQE hTE hSeed hA)
  have hNegRO := negligible_inv_two_pow_of_le hSeedLen
  negligible using
    fun n => succProbability_sharedSeedPRGROMLeakBindKPKGame_le hPQWF hPQSeed hTWF hQB
/-- **Programmable-`PRG`-ROM shared-seed CG `LEAK-BIND-K-CT`** (PR `#130`, §6.4.2; `PRG` ROM). -/
theorem cgSharedSeed_prgROM_leakBindKCT (hPQBind : pq.LeakBindKCT) (hGrpWF : grp.WellFormed)
    (hGrpE : grp.Efficient) (A : SharedSeedROMAdv ROMKCTIn)
    (hA : A.IsPPT (encKeyedKCTIn encByteList)) : Negligible fun n => Experiment.succProbability
      (sharedSeedPRGROMLeakBindKCTGame pq grp.toKEM seedLen (c2priExpandedDecKDF pq grp.toKEM label)
        H A n) :=
  ckSharedSeed_prgROM_leakBindKCT hCR hPQWF hPQSeed hPQE hSeed hSeedLen hLabel hPQBind
    hGrpWF.toKEM hGrpE.toKEM A hA
/-- **Programmable-`PRG`-ROM shared-seed CG `LEAK-BIND-K-PK`** (PR `#130`, §6.4.2; `PRG` ROM). -/
theorem cgSharedSeed_prgROM_leakBindKPK (hPQBind : pq.LeakBindKPK) (hGrpWF : grp.WellFormed)
    (hGrpE : grp.Efficient) (A : SharedSeedROMAdv ROMKPKIn)
    (hA : A.IsPPT (encKeyedKPKIn encByteList)) : Negligible fun n => Experiment.succProbability
      (sharedSeedPRGROMLeakBindKPKGame pq grp.toKEM seedLen (c2priExpandedDecKDF pq grp.toKEM label)
        H A n) :=
  ckSharedSeed_prgROM_leakBindKPK hCR hPQWF hPQSeed hPQE hSeed hSeedLen hLabel hPQBind
    hGrpWF.toKEM hGrpE.toKEM A hA
end ROMTheorems
end SharedSeedROMProofs
/-! ### Section 4: Cross-Instantiation Domain Separation (Section 6.5.1) -/
section CrossInstance
variable {SK₁ SK₂ : Type} {e₁ : SK₁ ↪ List Bool} {e₂ : SK₂ ↪ List Bool}
  {dec₁ : ℕ → SK₁ → List Byte → Option (List Byte)}
  {dec₂ : ℕ → SK₂ → List Byte → Option (List Byte)} {H : List Bool → List Bool → List Bool}
/-- **Deterministic cross-instantiation domain separation** ([ConnollyBarnesGrubbs2026], §6.5.1). -/
theorem crossInstance_suffixFree_implies_kdf_collision {K : Type} {labels : Set (List Byte)}
    (hSF : Cslib.Language.IsSuffixFree labels) {kdf : List Byte → K} {p₁ p₂ l₁ l₂ : List Byte}
    (hl₁ : l₁ ∈ labels) (hl₂ : l₂ ∈ labels) (hne : l₁ ≠ l₂)
    (heq : kdf (p₁ ++ l₁) = kdf (p₂ ++ l₂)) :
    p₁ ++ l₁ ≠ p₂ ++ l₂ ∧ kdf (p₁ ++ l₁) = kdf (p₂ ++ l₂) :=
  ⟨fun h => hne (hSF.append_inj hl₁ hl₂ h).2, heq⟩
/-- Cross-instantiation multi-instance binding game ([ConnollyBarnesGrubbs2026], §6.5.1). -/
noncomputable abbrev crossInstanceBindGame (dec₁ : ℕ → SK₁ → List Byte → Option (List Byte))
    (dec₂ : ℕ → SK₂ → List Byte → Option (List Byte)) (H : List Bool → List Bool → List Bool)
    (A : ℕ → List Bool → ProbComp (SK₁ × List Byte × SK₂ × List Byte)) (n : ℕ) : ProbComp Bool :=
  runBind (fun n hk => some <$> A n hk) (fun _ => true)
    (fun n ⟨sk₁, ct₁, _, _⟩ => dec₁ n sk₁ ct₁) (fun n ⟨_, _, sk₂, ct₂⟩ => dec₂ n sk₂ ct₂) H n
variable (hCR : CollisionResistant H)
  (hDec₁ : ComputableInPolyTime (fun p : ℕ × SK₁ × List Byte => dec₁ p.1 p.2.1 p.2.2)
    (encCallArg e₁ encByteList) encOptBytes)
  (hDec₂ : ComputableInPolyTime (fun p : ℕ × SK₂ × List Byte => dec₂ p.1 p.2.1 p.2.2)
    (encCallArg e₂ encByteList) encOptBytes)
  (A : ℕ → List Bool → ProbComp (SK₁ × List Byte × SK₂ × List Byte))
  (hA : IsPPT (encCrossClaim e₁ e₂) A)
include hCR hDec₁ hDec₂ A hA
/-- **Asymptotic cross-instantiation binding security** ([ConnollyBarnesGrubbs2026], §6.5.1). -/
theorem crossInstanceBind_of_collisionResistant {labels : ℕ → Set (List Byte)}
    {l₁ l₂ : ℕ → List Byte} (hSF : ∀ n, Cslib.Language.IsSuffixFree (labels n))
    (hl₁ : ∀ n, l₁ n ∈ labels n) (hl₂ : ∀ n, l₂ n ∈ labels n) (hne : ∀ n, l₁ n ≠ l₂ n)
    (hSuf₁ : ∀ n sk ct b, dec₁ n sk ct = some b → ∃ p, b = p ++ l₁ n)
    (hSuf₂ : ∀ n sk ct b, dec₂ n sk ct = some b → ∃ p, b = p ++ l₂ n) :
    Negligible fun n => Experiment.succProbability (crossInstanceBindGame dec₁ dec₂ H A n) := by
  refine bind_of_cr (encCfg := encCrossClaim e₁ e₂) (by realize_ppt)
    (hDec₁.comp (g := fun p : ℕ × SK₁ × List Byte × SK₂ × List Byte => (p.1, p.2.1, p.2.2.1))
      (by polytime))
    (hDec₂.comp (g := fun p : ℕ × SK₁ × List Byte × SK₂ × List Byte => (p.1, p.2.2.2.1, p.2.2.2.2))
      (by polytime)) hCR fun n _ _ _ _ _ _ hb₁ hb₂ heq => ?_
  obtain ⟨⟨p₁, rfl⟩, ⟨p₂, rfl⟩⟩ := And.intro (hSuf₁ n _ _ _ hb₁) (hSuf₂ n _ _ _ hb₂)
  exact hne n ((hSF n).append_inj (hl₁ n) (hl₂ n) heq).2
/-- **Cross-instantiation binding for concrete CFRG labels** ([ConnollyBarnes2026], §6). -/
theorem concreteHybridLabels_crossInstanceBind_of_cr {l₁ l₂ : List Byte}
    (hl₁ : l₁ ∈ ({mlkem768P256Label, xWingLabel, mlkem1024P384Label} : Set (List Byte)))
    (hl₂ : l₂ ∈ ({mlkem768P256Label, xWingLabel, mlkem1024P384Label} : Set (List Byte)))
    (hne : l₁ ≠ l₂) (hSuf₁ : ∀ n sk ct b, dec₁ n sk ct = some b → ∃ p, b = p ++ l₁)
    (hSuf₂ : ∀ n sk ct b, dec₂ n sk ct = some b → ∃ p, b = p ++ l₂) :
    Negligible fun n => Experiment.succProbability (crossInstanceBindGame dec₁ dec₂ H A n) :=
  crossInstanceBind_of_collisionResistant hCR hDec₁ hDec₂ A hA
    (labels := fun _ => {mlkem768P256Label, xWingLabel, mlkem1024P384Label})
    (l₁ := fun _ => l₁) (l₂ := fun _ => l₂) (fun _ => concreteHybridLabels_isSuffixFree)
    (fun _ => hl₁) (fun _ => hl₂) (fun _ => hne) hSuf₁ hSuf₂
end CrossInstance
/-! ### Section 5: Checked Negative Attack Witnesses and Non-Vacuity -/
/-- Compressing 1-byte constant-secret `ByteKEMFamily` sampling `[0x00]` or `[0x01]` uniformly. -/
noncomputable def twoKeyConstByteKEMFamily : ByteKEMFamily where
  kem _ := ⟨(fun b => some (if b then [0x01] else [0x00], [0x00])) <$> ProbComp.uniform Bool,
    fun seed => if seed.length = 1 then some (seed, [0x00]) else none,
    fun ek => if ek.length = 1 then pure (some ([0x00], [0x00])) else pure none,
    fun _ ct => if ct.length = 1 then some [0x00] else none⟩
  sizes _ := ⟨1, 1, 1, 1, 1⟩
/-- Trivial empty `ByteKEMFamily` for negative ROM witnesses. -/
noncomputable def trivialTradByteKEMFamily : ByteKEMFamily where
  kem _ := ⟨pure (some ([], [])), fun _ => some ([], []), fun _ => pure (some ([], [])),
    fun _ _ => some []⟩
  sizes _ := ⟨0, 0, 0, 0, 0⟩
/-- Trivial constant KDF ignoring both key and input. -/
def constKDF : List Bool → List Bool → List Bool := fun _ _ => []
private theorem succProb_eq_one {g : ProbComp Bool} (h : ProbComp.eval g = PMF.pure true) :
    Experiment.succProbability g = 1 := by
  simp [Experiment.succProbability, Game.succProbability, h]
private noncomputable def twoCoinNeq : ProbComp Bool := do
  let b₁ ← ProbComp.uniform Bool
  let b₂ ← ProbComp.uniform Bool
  return decide (b₁ ≠ b₂)
private theorem succProbability_twoCoinNeq : Experiment.succProbability twoCoinNeq = 1 / 2 := by
  have hev : (ProbComp.eval twoCoinNeq) true = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    simp only [twoCoinNeq, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      tsum_bool]
    norm_num
    simpa [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_inv] using congrArg ENNReal.ofNNReal
      (show ((2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹) = (1 / 2 : ℝ≥0) by norm_num)
  ennreal_to_nnreal [Experiment.succProbability, Game.succProbability] using hev
/-- Checked negative witness for `leakBindKPKGame` (probability `1 / 2`). -/
theorem succProbability_leakBindKPKGame_const_eq_half (n : ℕ) :
    Experiment.succProbability (leakBindKPKGame twoKeyConstByteKEMFamily
      (fun _ => pure ⟨[0x00], [0x00]⟩) n) = 1 / 2 := by
  rw [← succProbability_twoCoinNeq]
  refine congrArg Game.succProbability ?_
  simp only [leakBindKPKGame, twoCoinNeq, twoKeyConstByteKEMFamily, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, PMF.pure_bind, Function.comp_def]
  exact PMF.bind_congr_on_support _ _ _ fun b₁ _ => PMF.bind_congr_on_support _ _ _ fun b₂ _ => by
    cases b₁ <;> cases b₂ <;> simp [isLeakBindKPKWin, optSomeEq]
/-- Non-vacuity of `ByteKEMFamily.LeakBindKPK`. -/
theorem not_leakBindKPK_constKey : ¬ twoKeyConstByteKEMFamily.LeakBindKPK := fun h =>
  not_negligible_const (c := 1 / 2) (by norm_num) <| by
    simpa [succProbability_leakBindKPKGame_const_eq_half] using
      h (fun _ => pure ⟨[0x00], [0x00]⟩) (by realize_ppt)
/-- Checked negative witness for `leakBindKCTGame` (probability `1`). -/
theorem succProbability_leakBindKCTGame_const_eq_one (n : ℕ) :
    Experiment.succProbability (leakBindKCTGame twoKeyConstByteKEMFamily
      (fun _ => pure ⟨[0x00], [0x01]⟩) n) = 1 := succProb_eq_one <| by
  simp [leakBindKCTGame, twoKeyConstByteKEMFamily, isLeakBindKCTWin, optSomeEq, PMF.map,
    Function.comp_def, PMF.bind_const]
/-- Non-vacuity of `ByteKEMFamily.LeakBindKCT`. -/
theorem not_leakBindKCT_constKey : ¬ twoKeyConstByteKEMFamily.LeakBindKCT := fun h =>
  not_negligible_const (c := 1) one_ne_zero <| by
    simpa [succProbability_leakBindKCTGame_const_eq_one] using
      h (fun _ => pure ⟨[0x00], [0x01]⟩) (by realize_ppt)
/-- Checked negative witness for `keyedLeakBindKPKGame` under `constKDF` (probability `1 / 2`). -/
theorem succProbability_keyedLeakBindKPKGame_constKDF_eq_half (n : ℕ) :
    Experiment.succProbability (keyedLeakBindKPKGame
      (fun n => (twoKeyConstByteKEMFamily.kem n).generateKeyPair) (fun _ _ _ => some [0x00])
      constKDF (fun _ => pure ⟨[0x00], [0x00]⟩) n) = 1 / 2 := by
  rw [← succProbability_twoCoinNeq]
  refine congrArg Game.succProbability ?_
  simp only [keyedLeakBindKPKGame, twoCoinNeq, runBind, setupRun, setupTwoKeys,
    twoKeyConstByteKEMFamily, pmf_norm, isKDFBindWin, optSomeEq, constKDF, Option.bind_some,
    Option.map_some, Function.comp_def, decide_true, Bool.and_true]
  rw [PMF.bind_const]
  exact PMF.bind_congr_on_support _ _ _ fun b₁ _ => PMF.bind_congr_on_support _ _ _ fun b₂ _ => by
    cases b₁ <;> cases b₂ <;> simp
/-- Checked negative witness for `keyedLeakBindKCTGame` under `constKDF` (probability `1`). -/
theorem succProbability_keyedLeakBindKCTGame_constKDF_eq_one (n : ℕ) :
    Experiment.succProbability (keyedLeakBindKCTGame
      (fun n => (twoKeyConstByteKEMFamily.kem n).generateKeyPair) (fun _ _ _ => some [0x00])
      constKDF (fun _ => pure ⟨[0x00], [0x01]⟩) n) = 1 := succProb_eq_one <| by
  simp [keyedLeakBindKCTGame, runBind, setupRun, twoKeyConstByteKEMFamily, isKDFBindWin,
    optSomeEq, constKDF, PMF.bind_const, PMF.map, Function.comp_def]
/-- Checked negative witness for `sharedSeedPRGROMLeakBindKCTGame` under `constKDF` (prob `1`). -/
theorem succProbability_sharedSeedPRGROMLeakBindKCTGame_constKDF_eq_one (n : ℕ) :
    Experiment.succProbability (sharedSeedPRGROMLeakBindKCTGame twoKeyConstByteKEMFamily
      trivialTradByteKEMFamily (fun _ => 1) (fun _ _ _ => some [0x00]) constKDF
      ⟨fun _ _ => pure [], fun _ _ => pure ⟨[0x00], [0x01]⟩⟩ n) = 1 := succProb_eq_one <| by
  simp only [sharedSeedPRGROMLeakBindKCTGame, runBind, romRun, romKeyGenKCT, romSampleKey, runPRG,
    prgRO, ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind, twoKeyConstByteKEMFamily,
    trivialTradByteKEMFamily]
  refine (PMF.bind_congr_on_support _ _ _ fun _ _ =>
    (PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans (PMF.bind_const _ _)).trans
    (PMF.bind_const _ _)
  rw [prgRandomOracle_miss (length_of_mem_support_sampleBytes hs) rfl, PMF.bind_map]
  refine (PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _)
  have hlen := BitString.length_of_mem_support_uniformList hv
  simp [expandFromPRGBits, splitBytes, Decoder.byteList, FixedBytes.length_toList, hlen,
    isKDFBindWin, optSomeEq, constKDF]
/-- Checked negative witness for `sharedSeedPRGROMLeakBindKPKGame` under `constKDF` (> 0). -/
theorem succProbability_sharedSeedPRGROMLeakBindKPKGame_constKDF_pos (n : ℕ) :
    0 < Experiment.succProbability (sharedSeedPRGROMLeakBindKPKGame twoKeyConstByteKEMFamily
      trivialTradByteKEMFamily (fun _ => 1) (fun _ _ _ => some [0x00]) constKDF
      ⟨fun _ _ => pure [], fun _ _ => pure ⟨[0x00], [0x00]⟩⟩ n) := by
  have h8 (b : Byte) : encByteList [b] ∈ (BitString.uniformList 8).support :=
    BitString.mem_support_uniformList_iff.mpr (by simp)
  have hSB (b : Byte) : [b] ∈ (ProbComp.eval (sampleBytes 1)).support := by
    rw [sampleBytes, ProbComp.eval_map, BitString.eval_sampleList, PMF.mem_support_map_iff]
    exact ⟨encByteList [b], h8 b, Decoder.byteList_decode_enc [b]⟩
  have hmiss (b : Byte) (c : ROCache) (hm : c.lookup (encByteList [b]) = none) :
      (encByteList [b], (encByteList [b], encByteList [b]) :: c) ∈
        (ProbComp.eval (prgRandomOracle 1 1 (encByteList [b]) c)).support := by
    rw [prgRandomOracle_miss (sL := 1) rfl hm, PMF.mem_support_map_iff]
    exact ⟨_, h8 b, rfl⟩
  have hexp (b : Byte) : expandFromPRGBits twoKeyConstByteKEMFamily trivialTradByteKEMFamily n
      (encByteList [b]) = some ([b], ⟨[0x00], [], [b], []⟩) := by
    rw [expandFromPRGBits, Decoder.byteList_decode_enc]
    simp [splitBytes, twoKeyConstByteKEMFamily, trivialTradByteKEMFamily,
      encodeHybridPublicKeyBytes]
  refine ENNReal.toNNReal_pos ((PMF.mem_support_iff ..).mp ?_) (PMF.apply_ne_top _ _)
  simp only [sharedSeedPRGROMLeakBindKPKGame, runBind, romRun, romKeyGenKPK, romSampleKey, runPRG,
    prgRO, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind,
    PMF.mem_support_bind_iff]
  have hne : encByteList [0x01] ≠ encByteList [0x00] := fun h => by cases encByteList.injective h
  refine ⟨List.replicate n false,
    BitString.mem_support_uniformList_iff.mpr (List.length_replicate ..),
    [0x00], hSB 0x00, _, hmiss 0x00 [] rfl,
    [0x01], hSB 0x01, _, hmiss 0x01 _ (by simp only [List.lookup, beq_false_of_ne hne]), ?_⟩
  simp only [hexp, Option.map_some, Option.bind_some, isKDFBindWin, optSomeEq, constKDF,
    Function.comp_def, decide_true, Bool.and_true, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_pure, PMF.pure_bind,
    PMF.mem_support_pure_iff]
  exact ⟨_, rfl, by simp [ProbComp.eval_pure]⟩
/-- Checked negative witness for `crossInstanceBindGame` under `constKDF` (probability `1`). -/
theorem succProbability_crossInstanceBindGame_constKDF_eq_one (n : ℕ) :
    Experiment.succProbability (crossInstanceBindGame (fun _ (_ _ : List Byte) => some [0x00])
      (fun _ (_ _ : List Byte) => some [0x01]) constKDF
      (fun _ _ => pure ([], [], [], [])) n) = 1 := succProb_eq_one <| by
  simp [crossInstanceBindGame, runBind, isKDFBindWin, optSomeEq, constKDF, PMF.map,
    Function.comp_def, PMF.bind_const]
end Cslib.Crypto.Protocols.KEM.HybridCombiner
