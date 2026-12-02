/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Composition
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Time
public import CslibFrontier.Foundations.Data.BitString.WordsOfLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators

/-!
# Native zero-link choice on the original adversary tape

Only the key and encrypted-link prefix enters the artifact machine. Its encoded public output and
the remaining raw tape are the two arguments of the adversary's native choice machine.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Turing.MultiTapeTM

/-- Number of key and encryption bits preceding the adversary's choice bits. -/
def ModLeveledPrimitiveParameters.zeroLinkPrefix (m : ModLeveledPrimitiveParameters) : ℕ :=
  m.depth * m.keyCoins + m.depth * m.capacity * m.encCoins

/-- Compact input of the zero-link artifact traversal. -/
def ModLeveledGameParameters.zeroChoiceJob (p : ModLeveledGameParameters)
    (pk tape : List Bool) : ModLeveledChoiceJob :=
  ⟨p.primitive, pk, tape.take p.primitive.zeroLinkPrefix⟩

/-- Generated key rows in a compact zero-link job. -/
def ModLeveledChoiceJob.zeroKeys (j : ModLeveledChoiceJob)
    (evalK : ℕ → List Bool → List Bool × List Bool) : List (List Bool × List Bool) :=
  (BitString.listRows j.primitive.depth j.primitive.keyCoins
    (j.seed.take (j.primitive.depth * j.primitive.keyCoins))).map (evalK j.primitive.n)

/-- The native zero-link traversal returns the parameter and structured public artifact. -/
def ModLeveledChoiceJob.zeroArtifact (j : ModLeveledChoiceJob)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool) :
    ℕ × List (List Bool) × List (List (List Bool)) :=
  let m := j.primitive
  let keys := j.zeroKeys evalK
  (m.n, j.pk :: keys.map Prod.fst, Scheme.encryptKeyLinksCoins evalE m.n m.encCoins m.capacity
    true ((j.pk, (keys.headD ([], [])).2) :: keys)
    ((j.seed.drop (m.depth * m.keyCoins)).take (m.depth * m.capacity * m.encCoins)))

/-- Inputs to the external choice callback after running the compact job. -/
def ModLeveledGameParameters.zeroChoiceArg (p : ModLeveledGameParameters)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (pk tape : List Bool) : (ℕ × List Bool) × List Bool :=
  let a := (p.zeroChoiceJob pk tape).zeroArtifact evalK evalE
  ((a.1, encPublicKey a.2), tape.drop p.primitive.zeroLinkPrefix)

/-- The cut through the primitive prefix preserves the original replay on all raw tapes. -/
theorem ModLeveledGameParameters.zeroLinkChooseCoins_eq (p : ModLeveledGameParameters)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (pk tape : List Bool) :
    zeroLinkChooseCoins evalK evalE evalCh p.primitive.n p.primitive.depth p.primitive.capacity
      p.primitive.keyCoins p.primitive.encCoins pk tape =
      evalCh (p.zeroChoiceArg evalK evalE pk tape).1 (p.zeroChoiceArg evalK evalE pk tape).2 := by
  simp [zeroLinkChooseCoins, zeroChoiceArg, zeroChoiceJob, ModLeveledChoiceJob.zeroArtifact,
    ModLeveledChoiceJob.zeroKeys, ModLeveledPrimitiveParameters.zeroLinkPrefix, List.drop_take,
    List.drop_drop, List.take_take]

/-- Preparing the compact job uses a fixed polynomial in the primitive metadata and a linear
pass over the entire framed external input. Both native clocks are charged on their actual
arguments, separately for time and workspace. -/
theorem ModLeveledGameParameters.exists_zeroChoice_comp :
    ∃ d : ℕ, ∀ (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
      (TA SA : ModLeveledChoiceJob → ℕ) (TC SC : (ℕ × List Bool) × List Bool → ℕ),
      ComputableInO (fun j => j.zeroArtifact evalK evalE) encModLeveledChoiceJob
        (encProd encUnary encPublicKey) TA SA →
      ComputableInO (fun x => evalCh x.1 x.2) (encProd (encProd encUnary encBits) encBits)
        (Encryption.encChoiceOut encBool) TC SC →
      let cost := fun x : ModLeveledGameParameters × List Bool × List Bool =>
        (encModLeveledChoiceReplay x).length +
          ((encModLeveledPrimitiveParameters x.1.primitive).length + 1) ^ d
      let job := fun x : ModLeveledGameParameters × List Bool × List Bool =>
        x.1.zeroChoiceJob x.2.1 x.2.2
      let arg := fun x : ModLeveledGameParameters × List Bool × List Bool =>
        x.1.zeroChoiceArg evalK evalE x.2.1 x.2.2
      ComputableInO (fun x => zeroLinkChooseCoins evalK evalE evalCh x.1.primitive.n
        x.1.primitive.depth x.1.primitive.capacity x.1.primitive.keyCoins x.1.primitive.encCoins
        x.2.1 x.2.2) encModLeveledChoiceReplay (Encryption.encChoiceOut encBool)
        (fun x => cost x + TA (job x) + TC (arg x)) (fun x => cost x + SA (job x) + SC (arg x)) := by
  have hcut : ComputableInPolyTime ModLeveledPrimitiveParameters.zeroLinkPrefix
      encModLeveledPrimitiveParameters encUnary := by
    unfold ModLeveledPrimitiveParameters.zeroLinkPrefix
    fun_prop
  obtain ⟨d, e, hcut⟩ := hcut.exists_degree
  refine ⟨d, fun evalK evalE evalCh TA SA TC SC ha hc => ?_⟩
  have hm := ComputableInO.fst encModLeveledGameParameters (encProd encBits encBits)
  have hp := encModLeveledGameParameters_primitive_inO.comp_linear hm
  have hs := ComputableInO.snd encModLeveledGameParameters (encProd encBits encBits)
  have ht := hs.snd'
  have harg := ht.prod (hcut.inO.comp hp)
  have htake := (ComputableInO.of_linear ComputableInDegree.bitsTake).comp_linear harg
  have hdrop := (ComputableInO.of_linear ComputableInDegree.bitsDrop).comp_linear harg
  have hj := encModLeveledChoiceJob_mk_inO hp hs.fst' htake
  have hencoded := ha.of_enc_eq (encC := encProd encUnary encBits)
    (g := fun j => ((j.zeroArtifact evalK evalE).1, encPublicKey (j.zeroArtifact evalK evalE).2))
    (fun _ => rfl)
  have h := hc.comp ((hencoded.comp hj).prod hdrop)
  simp_rw [ModLeveledGameParameters.zeroLinkChooseCoins_eq]
  exact h.mono 16 (fun x => by dsimp only [Function.comp_apply, zeroChoiceJob,
    zeroChoiceArg, encModLeveledChoiceReplay]; omega) (fun x => by
    dsimp only [Function.comp_apply, zeroChoiceJob, zeroChoiceArg, encModLeveledChoiceReplay]; omega)


/-- The largest key cost on the rows that this job traverses. -/
def ModLeveledChoiceJob.zeroKeyMax (j : ModLeveledChoiceJob)
    (f : ℕ × List Bool → ℕ) : ℕ :=
  listMax (fun row => f (j.primitive.n, row)) (BitString.listRows j.primitive.depth
    j.primitive.keyCoins (j.seed.take (j.primitive.depth * j.primitive.keyCoins)))

/-- The actual adjacent key pairs, including the initial placeholder secret. -/
def ModLeveledChoiceJob.zeroEdges (j : ModLeveledChoiceJob)
    (keys : List (List Bool × List Bool)) :=
  ((j.pk, (keys.headD ([], [])).2) :: keys).zip keys

/-- Maximum secret width on the adjacent pairs. -/
def ModLeveledChoiceJob.zeroWidth (j : ModLeveledChoiceJob)
    (keys : List (List Bool × List Bool)) : ℕ :=
  listMax (fun edge => edge.1.2.length) (j.zeroEdges keys)

/-- Maximum cost on an actual encrypted bit and a seed of the allocated width. Edges with an
empty source secret execute no encryption. -/
noncomputable def ModLeveledChoiceJob.zeroLinkMax (j : ModLeveledChoiceJob)
    (keys : List (List Bool × List Bool)) (f : (ℕ × List Bool × Bool) × List Bool → ℕ) : ℕ :=
  listMax (fun edge => listMax (fun bit => (BitString.wordsOfLength j.primitive.encCoins).sup
    (fun seed => f ((j.primitive.n, edge.2.1, bit), seed))) (List.replicate edge.1.2.length false))
    (j.zeroEdges keys)

private theorem le_zeroLinkMax (j : ModLeveledChoiceJob) (keys : List (List Bool × List Bool))
    (f : (ℕ × List Bool × Bool) × List Bool → ℕ) (edge) (he : edge ∈ j.zeroEdges keys)
    (bit : Bool) (hb : bit ∈ List.replicate edge.1.2.length false)
    (seed : List Bool) (hs : seed.length = j.primitive.encCoins) :
    f ((j.primitive.n, edge.2.1, bit), seed) ≤ j.zeroLinkMax keys f := by
  apply le_trans _ (le_listMax (f := fun e => listMax (fun b =>
    (BitString.wordsOfLength j.primitive.encCoins).sup (fun s => f ((j.primitive.n, e.2.1, b), s)))
    (List.replicate e.1.2.length false)) he)
  apply le_trans _ (le_listMax (f := fun b => (BitString.wordsOfLength j.primitive.encCoins).sup
    (fun s => f ((j.primitive.n, edge.2.1, b), s))) hb)
  exact Finset.le_sup (f := fun s => f ((j.primitive.n, edge.2.1, bit), s))
    (BitString.mem_wordsOfLength.mpr hs)

/-- The compact-job size, including the generated keys and the largest participating ciphertext.
It only measures values used by the primitive traversal. -/
noncomputable def ModLeveledChoiceJob.zeroSize (j : ModLeveledChoiceJob)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool) : ℕ :=
  (encModLeveledPrimitiveParameters j.primitive).length + (encModLeveledChoiceJob j).length +
    (encProd encModLeveledChoiceJob (encList (encProd encBits encBits)) (j, j.zeroKeys evalK)).length +
    j.primitive.depth + j.zeroKeyMax (fun x => (encProd encBits encBits (evalK x.1 x.2)).length) +
    j.zeroLinkMax (j.zeroKeys evalK) (fun x => (evalE x.1 x.2).length)

/-- The original zero-link branch has a single native machine. The polynomial for the compact
primitive work precedes all component algorithms and clocks. The final choice receives the
actual correlated artifact and the original suffix on arbitrary raw inputs. -/
theorem exists_zeroLinkChoose_time_bound :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧ Monotone P ∧
      ∀ (evalK : ℕ → List Bool → List Bool × List Bool)
        (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
        (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
        (TC SC : (ℕ × List Bool) × List Bool → ℕ),
      ComputableInO (fun x => evalK x.1 x.2) (encProd encUnary encBits) (encProd encBits encBits)
        TK SK →
      ComputableInO (fun x => evalE x.1 x.2) (encProd (encKeyedInput encBool) encBits)
        encBits TE SE →
      ComputableInO (fun x => evalCh x.1 x.2) (encProd (encProd encUnary encBits) encBits)
        (Encryption.encChoiceOut encBool) TC SC →
      let job := fun x : ModLeveledGameParameters × List Bool × List Bool =>
        x.1.zeroChoiceJob x.2.1 x.2.2
      let arg := fun x : ModLeveledGameParameters × List Bool × List Bool =>
        x.1.zeroChoiceArg evalK evalE x.2.1 x.2.2
      let prep := fun x => (encModLeveledChoiceReplay x).length + P ((job x).zeroSize evalK evalE)
      ComputableInO (fun x => zeroLinkChooseCoins evalK evalE evalCh x.1.primitive.n
        x.1.primitive.depth x.1.primitive.capacity x.1.primitive.keyCoins x.1.primitive.encCoins
        x.2.1 x.2.2) encModLeveledChoiceReplay (Encryption.encChoiceOut encBool)
        (fun x => let j := job x
                  let keys := j.zeroKeys evalK
                  prep x + (j.primitive.depth + 1) * j.zeroKeyMax TK +
                    (j.primitive.depth + 1) * (j.zeroWidth keys + 1) * j.zeroLinkMax keys TE +
                    TC (arg x))
        (fun x => let j := job x
                  prep x + max (j.zeroKeyMax SK) (max (j.zeroLinkMax (j.zeroKeys evalK) SE)
                    (SC (arg x)))) := by
  have hp : ComputableInPolyTime ModLeveledChoiceJob.primitive encModLeveledChoiceJob
      encModLeveledPrimitiveParameters := by fun_prop
  obtain ⟨PK, PL, PP, hPK, hPL, hPP, hart⟩ := exists_zeroLinkArtifact_time_bound
    (encModLeveledPrimitiveParameters_n_polyTime hp) (encModLeveledPrimitiveParameters_depth_polyTime hp)
    (encModLeveledPrimitiveParameters_capacity_polyTime hp)
    (encModLeveledPrimitiveParameters_keyCoins_polyTime hp)
    (encModLeveledPrimitiveParameters_encCoins_polyTime hp)
    (challengePk := ModLeveledChoiceJob.pk) (tape := ModLeveledChoiceJob.seed) (by fun_prop) (by fun_prop)
  obtain ⟨d, hcomp⟩ := ModLeveledGameParameters.exists_zeroChoice_comp
  obtain ⟨cK, dK, hK⟩ := polynomiallyBounded_iff_le.mp hPK
  obtain ⟨cL, dL, hL⟩ := polynomiallyBounded_iff_le.mp hPL
  obtain ⟨cP, dP, hP⟩ := polynomiallyBounded_iff_le.mp hPP
  let P := fun v : ℕ => (v + 1)^d + v + cK * (v + 1)^dK + (v + 1)^3 +
    2 * (cP * (v + 1)^dP) + cL * (v + 1)^dL * (v + 1)
  refine ⟨P, by dsimp only [P]; fun_prop, fun u v huv => by dsimp only [P]; gcongr,
    fun evalK evalE evalCh TK SK TE SE TC SC hk he hc => ?_⟩
  have ha := hart evalK evalE TK SK TE SE hk he (fun j => j.zeroKeyMax TK)
    (fun j => j.zeroKeyMax SK) (fun j => j.zeroKeyMax (fun x => (encProd encBits encBits
      (evalK x.1 x.2)).length)) (fun j ks => j.zeroLinkMax ks TE)
    (fun j ks => j.zeroLinkMax ks SE) (fun j ks => j.zeroLinkMax ks (fun x => (evalE x.1 x.2).length))
    ModLeveledChoiceJob.zeroWidth (fun j _ hj => le_listMax (f := fun row => TK (j.primitive.n, row)) hj)
    (fun j _ hj => le_listMax (f := fun row => SK (j.primitive.n, row)) hj)
    (fun j _ hj => le_listMax (f := fun row => (encProd encBits encBits (evalK j.primitive.n row)).length) hj) (fun _ _ _ hj =>
      le_listMax (f := fun edge => edge.1.2.length) hj)
    (fun j ks => le_zeroLinkMax j ks TE) (fun j ks => le_zeroLinkMax j ks SE)
    (fun j ks => le_zeroLinkMax j ks (fun x => (evalE x.1 x.2).length))
  have h := hcomp evalK evalE evalCh _ _ TC SC ha hc
  let size := fun j : ModLeveledChoiceJob => (encProd encModLeveledChoiceJob
    (encList (encProd encBits encBits)) (j, j.zeroKeys evalK)).length
  let K := fun j : ModLeveledChoiceJob => j.zeroKeyMax (fun x => (encProd encBits encBits
    (evalK x.1 x.2)).length)
  let L := fun j : ModLeveledChoiceJob => j.zeroLinkMax (j.zeroKeys evalK)
    (fun x => (evalE x.1 x.2).length)
  have hprep (j : ModLeveledChoiceJob) :
      ((encModLeveledPrimitiveParameters j.primitive).length + 1)^d +
        (encModLeveledChoiceJob j).length + PK (encModLeveledChoiceJob j).length +
        (j.primitive.depth + 1) * (j.primitive.depth * (K j + 1)) +
        (2 * PP (size j) + PL (size j) * (L j + 1)) ≤ P (j.zeroSize evalK evalE) := by
    let v := j.zeroSize evalK evalE
    have hv : v = (encModLeveledPrimitiveParameters j.primitive).length +
        (encModLeveledChoiceJob j).length + size j + j.primitive.depth + K j + L j := rfl
    have hmeta : (encModLeveledPrimitiveParameters j.primitive).length ≤ v := by omega
    have hinput : (encModLeveledChoiceJob j).length ≤ v := by omega
    have hsize : size j ≤ v := by omega
    have hdepth : j.primitive.depth ≤ v := by omega
    have hkey : K j ≤ v := by omega
    have hct : L j ≤ v := by omega
    have hk' := (hK _).trans (Nat.mul_le_mul_left cK (Nat.pow_le_pow_left (Nat.succ_le_succ hinput) dK))
    have hl' := (hL _).trans (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (Nat.succ_le_succ hsize) dL))
    have hp' := (hP _).trans (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (Nat.succ_le_succ hsize) dP))
    change _ ≤ P v
    dsimp only [P]
    have hkeys : (j.primitive.depth + 1) * (j.primitive.depth * (K j + 1)) ≤ (v + 1)^3 := by
      rw [pow_succ, pow_two, Nat.mul_assoc]
      gcongr; omega
    have hprod := Nat.mul_le_mul hl' (Nat.succ_le_succ hct)
    have hpow := Nat.pow_le_pow_left (Nat.succ_le_succ hmeta) d
    simp only [Nat.succ_eq_add_one] at hk' hp' hpow hprod
    omega
  apply h.mono 3
  · intro x
    let j := x.1.zeroChoiceJob x.2.1 x.2.2
    have hp := hprep j
    let keys := j.zeroKeys evalK
    let t := TC (x.1.zeroChoiceArg evalK evalE x.2.1 x.2.2)
    let input := (encModLeveledChoiceReplay x).length
    let pow := ((encModLeveledPrimitiveParameters j.primitive).length + 1)^d
    let D := j.primitive.depth
    let enc := (D + 1) * (j.zeroWidth keys + 1) * j.zeroLinkMax keys TE
    change input + pow + ((encModLeveledChoiceJob j).length + PK (encModLeveledChoiceJob j).length +
      (D + 1) * (j.zeroKeyMax TK + D * (K j + 1)) +
      (2 * PP (size j) + PL (size j) * (L j + 1) + enc)) + t ≤
      3 * (input + P (j.zeroSize evalK evalE) + (D + 1) * j.zeroKeyMax TK + enc + t + 1)
    rw [Nat.mul_add]
    dsimp only [D, pow]
    omega
  · intro x
    let j := x.1.zeroChoiceJob x.2.1 x.2.2
    let keys := j.zeroKeys evalK
    let sc := SC (x.1.zeroChoiceArg evalK evalE x.2.1 x.2.2)
    let input := (encModLeveledChoiceReplay x).length
    let pow := ((encModLeveledPrimitiveParameters j.primitive).length + 1)^d
    have hp := hprep j
    have hsmall := Nat.le_mul_of_pos_left (j.primitive.depth * (K j + 1))
      (Nat.zero_lt_succ j.primitive.depth)
    simp only [Nat.succ_eq_add_one] at hsmall
    change input + pow + ((encModLeveledChoiceJob j).length + PK (encModLeveledChoiceJob j).length +
      j.zeroKeyMax SK + j.primitive.depth * (K j + 1) +
      (2 * PP (size j) + PL (size j) * (L j + 1) + j.zeroLinkMax keys SE)) + sc ≤
      3 * (input + P (j.zeroSize evalK evalE) + max (j.zeroKeyMax SK) (max (j.zeroLinkMax keys SE) sc) + 1)
    dsimp only [pow]
    omega

end Cslib.Crypto.Homomorphic.Leveled
