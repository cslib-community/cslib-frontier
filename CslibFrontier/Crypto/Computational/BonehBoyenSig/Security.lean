/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenSig
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Weak chosen-message security of Boneh–Boyen short signatures under `q`-SDH

Word-level key generation, signing, and pairing verification for Weak Boneh–Boyen signatures over a
decodable pairing-group family `P : DecodablePairingGroupFamily`, together with the weak
chosen-message attack game (`WeakCMA`) and a uniform strict-PPT reduction to `QSDHHard`.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.PublicKey`, `SecretKey`, `weakKeyGen`, `weakSignWord`,
  `weakVerifyWord`: word-level Weak Boneh–Boyen signature scheme.
* `Cslib.Crypto.BonehBoyenSig.WeakForger`, `WeakForger.IsPPT`, `weakCmaExperiment`,
  `weakCmaGame`, `WeakCMA`: two-stage weak chosen-message security experiment and predicate.
* `Cslib.Crypto.BonehBoyenSig.qsdhAdversary`: uniform strict-PPT `q`-SDH reduction.

## Main results

* `Cslib.Crypto.BonehBoyenSig.weakVerifyWord_weakSignWord`: completeness of word-level
  verification on honestly signed messages.
* `Cslib.Crypto.BonehBoyenSig.eq_encode_inv_of_weakVerifyWord`: algebraic extraction from an
  accepted word-level signature.
* `Cslib.Crypto.BonehBoyenSig.isPPT_qsdhAdversary`: uniform strict-PPT certificate for the
  `q`-SDH reduction.
* `Cslib.Crypto.BonehBoyenSig.succProbability_weakCmaGame_le`: concrete security bound
  `WeakCMA ≤ QSDH + 3 / 2 ^ n`.
* `Cslib.Crypto.BonehBoyenSig.QSDHHard.weakCma_bounded`, `QSDHHard.weakCma`: asymptotic
  `WeakCMA` security from `QSDHHard`.
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Probability Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF

/-! ### Unit exponent sampling -/

/-- Sample an approximately uniform unit modulo `F.order d` in `{1, …, F.order d - 1}` via
`ProbComp.sampleModNat`, within statistical distance `1 / 2 ^ n` of uniform on `(ZMod q)ˣ`. -/
@[expose] noncomputable def sampleUnitExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp ℕ :=
  (fun r => r % (F.order d - 1) + 1) <$>
    ProbComp.sampleModNat (n + (encNat (F.order d - 1)).length) (F.order d - 1)

theorem isPPTOn_sampleUnitExp (F : PrimeOrderGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encNat (fun a => sampleUnitExp F (n a) (d a)) := by
  have hord : ComputableInPolyTime (fun a => F.order (d a)) encIn encNat :=
    F.computableInPolyTime_order.comp hd
  have hm : ComputableInPolyTime (fun a => F.order (d a) - 1) encIn encNat :=
    ComputableInPolyTime.binary_sub' hord (ComputableInPolyTime.const 1)
  have hsample : IsPPTOn encIn encNat (fun a =>
      ProbComp.sampleModNat (n a + (encNat (F.order (d a) - 1)).length) (F.order (d a) - 1)) :=
    isPPTOn_sampleModNat
      (hn.unary_add' ((ComputableInPolyTime.encoding_length encNat).comp hm)) hm
  have hpost : ComputableInPolyTime (fun p : γ × ℕ => p.2 % (F.order (d p.1) - 1) + 1)
      (encProd encIn encNat) encNat := by
    have hm' := hm.comp (ComputableInPolyTime.fst encIn encNat)
    have hmod := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd encIn encNat) hm'
    exact ComputableInPolyTime.binary_add' hmod (ComputableInPolyTime.const 1)
  exact hsample.map_with hpost

/-- Map `z : ZMod (q - 1)` to `(z.val + 1 : ZMod q)ˣ` for prime `q`. -/
@[expose] noncomputable def zmodSubOneToUnit (q : ℕ) [Fact q.Prime] :
    ZMod (q - 1) → (ZMod q)ˣ := fun z =>
  let h1 : 1 < q := (Fact.out : q.Prime).one_lt
  have : NeZero (q - 1) := ⟨Nat.sub_ne_zero_of_lt h1⟩
  have hne : ((z.val + 1 : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff (z.val + 1) q).mp h0
    have hlt : z.val + 1 < q := by have := z.val_lt; omega
    exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (not_le_of_gt hlt)
  Units.mk0 ((z.val + 1 : ℕ) : ZMod q) hne

/-- Bijection `ZMod (q - 1) ≃ (ZMod q)ˣ` given by `z ↦ z.val + 1` for prime `q`. -/
@[expose] noncomputable def zmodSubOneEquivUnit (q : ℕ) [Fact q.Prime] :
    ZMod (q - 1) ≃ (ZMod q)ˣ := by
  have h1 : 1 < q := (Fact.out : q.Prime).one_lt
  have : NeZero (q - 1) := ⟨Nat.sub_ne_zero_of_lt h1⟩
  refine Equiv.ofBijective (zmodSubOneToUnit q) ?_
  have hinj : Function.Injective (zmodSubOneToUnit q) := by
    intro a b hab
    have hval : (((a.val + 1 : ℕ) : ZMod q)) = (((b.val + 1 : ℕ) : ZMod q)) :=
      congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hab
    have ha : a.val + 1 < q := by have := a.val_lt; omega
    have hb : b.val + 1 < q := by have := b.val_lt; omega
    have hnat : a.val + 1 = b.val + 1 := by
      have h1 := congrArg ZMod.val hval
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
    exact ZMod.val_injective (q - 1) (by omega)
  have hcard : Fintype.card (ZMod (q - 1)) = Fintype.card (ZMod q)ˣ := by
    rw [ZMod.card (q - 1), Fintype.card_units, ZMod.card q]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

private theorem zmodSubOneEquivUnit_coe (q : ℕ) [Fact q.Prime] (r : ℕ) :
    ((zmodSubOneEquivUnit q (r : ZMod (q - 1)) : (ZMod q)ˣ) : ZMod q) =
      ((r % (q - 1) + 1 : ℕ) : ZMod q) := by
  have h1 : 1 < q := (Fact.out : q.Prime).one_lt
  have : NeZero (q - 1) := ⟨Nat.sub_ne_zero_of_lt h1⟩
  dsimp only [zmodSubOneEquivUnit, zmodSubOneToUnit, Equiv.ofBijective, Equiv.coe_fn_mk,
    Units.val_mk0]
  rw [ZMod.val_natCast]

theorem advantage_bind_sampleUnitExp_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ → Game) :
    Game.advantage
      ((ProbComp.eval (sampleUnitExp F n d)).bind fun α =>
        k (zmodSubOneEquivUnit (F.order d) ((α : ZMod (F.order d - 1)) - 1)))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind k) ≤
      1 / 2 ^ n := by
  have h1 : 1 < F.order d := (F.prime_order d).one_lt
  have hpos : 0 < F.order d - 1 := Nat.sub_pos_of_lt h1
  have : NeZero (F.order d - 1) := ⟨Nat.ne_of_gt hpos⟩
  let f : ℕ → (ZMod (F.order d))ˣ := fun r =>
    zmodSubOneEquivUnit (F.order d) (r : ZMod (F.order d - 1))
  have hmap : (ProbComp.eval (sampleUnitExp F n d)).bind (fun α =>
      k (zmodSubOneEquivUnit (F.order d) ((α : ZMod (F.order d - 1)) - 1))) =
      ((ProbComp.eval (ProbComp.sampleModNat
        (n + (encNat (F.order d - 1)).length) (F.order d - 1))).map f).bind k := by
    simp only [sampleUnitExp, ProbComp.eval_map, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    dsimp only [Function.comp_def, f]
    congr 2
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ZMod.natCast_mod]
  have hunif : PMF.uniformOfFintype (ZMod (F.order d))ˣ =
      (PMF.uniformOfFintype (ZMod (F.order d - 1))).map (zmodSubOneEquivUnit (F.order d)) :=
    (PMF.uniformOfFintype_map_equiv (zmodSubOneEquivUnit (F.order d))).symm
  have hm_le : ((F.order d - 1 : ℕ) : ℝ) ≤ 2 ^ (encNat (F.order d - 1)).length := by
    exact_mod_cast (by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.lt_size_self (F.order d - 1)).le)
  rw [hmap, ← NNReal.coe_le_coe, Game.advantage_eq_nndist, coe_nndist, hunif]
  refine (PMF.dist_bind_le _ _ k).trans ?_
  have hdist : dist ((ProbComp.eval (ProbComp.sampleModNat
      (n + (encNat (F.order d - 1)).length) (F.order d - 1))).map f)
      ((PMF.uniformOfFintype (ZMod (F.order d - 1))).map (zmodSubOneEquivUnit (F.order d))) ≤
      ((F.order d - 1 : ℕ) : ℝ) / 2 ^ (n + (encNat (F.order d - 1)).length) := by
    have hcomp : ((ProbComp.eval (ProbComp.sampleModNat
        (n + (encNat (F.order d - 1)).length) (F.order d - 1))).map f) =
        ((ProbComp.eval (ProbComp.sampleModNat
          (n + (encNat (F.order d - 1)).length) (F.order d - 1))).map
            (Nat.cast : ℕ → ZMod (F.order d - 1))).map (zmodSubOneEquivUnit (F.order d)) := by
      rw [PMF.map_comp]; rfl
    rw [hcomp]
    refine (PMF.dist_map_le _ _ _).trans ?_
    exact_mod_cast ProbComp.dist_map_natCast_eval_sampleModNat_le
      (n + (encNat (F.order d - 1)).length) (F.order d - 1)
  refine hdist.trans ?_
  rw [Nat.add_comm n, pow_add, ← div_div, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow,
    NNReal.coe_ofNat]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hm_le) (by positivity)

private theorem sampleUnitExp_mem_range {F : PrimeOrderGroupFamily} {n : ℕ} {d : F.Desc} {α : ℕ}
    (hα : α ∈ (ProbComp.eval (sampleUnitExp F n d)).support) :
    1 ≤ α ∧ α < F.order d := by
  have h1 : 1 < F.order d := (F.prime_order d).one_lt
  have hpos : 0 < F.order d - 1 := Nat.sub_pos_of_lt h1
  simp only [sampleUnitExp, ProbComp.eval_map, PMF.mem_support_map_iff] at hα
  rcases hα with ⟨r, _, rfl⟩
  have hlt := Nat.mod_lt r hpos
  omega

private theorem zmodSubOneEquivUnit_sub_one {q α : ℕ} [Fact q.Prime] (h1 : 1 ≤ α) (h2 : α < q) :
    ((zmodSubOneEquivUnit q ((α : ZMod (q - 1)) - 1) : (ZMod q)ˣ) : ZMod q) = (α : ZMod q) := by
  have hq1 : 1 < q := (Fact.out : q.Prime).one_lt
  have : NeZero (q - 1) := ⟨Nat.sub_ne_zero_of_lt hq1⟩
  have heq : ((α - 1 : ℕ) : ZMod (q - 1)) = (α : ZMod (q - 1)) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [← heq, zmodSubOneEquivUnit_coe, Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

/-! ### Word-level Weak Boneh–Boyen signature scheme -/

/-- Word-level public key `(d, g₀', u)` where `g₀' = α • g₀` and `u = x • g₁`. -/
structure PublicKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Encoded re-randomized base generator `α • g₀`. -/
  g₀Word : List Bool
  /-- Encoded public key component `x • g₁`. -/
  uWord : List Bool

/-- Bit-string encoding of a Weak Boneh–Boyen public key. -/
@[expose] def encPublicKey (P : PairingGroupFamily) : PublicKey P ↪ List Bool where
  toFun pk := encProd P.G₀.encDesc (encProd encBits encBits) (pk.desc, (pk.g₀Word, pk.uWord))
  inj' a b h := by
    have hp := (encProd P.G₀.encDesc (encProd encBits encBits)).injective h
    rcases a with ⟨d₁, g₁, u₁⟩
    rcases b with ⟨d₂, g₂, u₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl⟩
    rfl

/-- Word-level secret key `(d, α, x)` storing scalar exponents in `ℕ`. -/
structure SecretKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Nonzero scalar exponent `α ∈ {1, …, q - 1}`. -/
  αNat : ℕ
  /-- Signing secret exponent `x ∈ {0, …, q - 1}`. -/
  xNat : ℕ

/-- Bit-string encoding of a Weak Boneh–Boyen secret key. -/
@[expose] def encSecretKey (P : PairingGroupFamily) : SecretKey P ↪ List Bool where
  toFun sk := encProd P.G₀.encDesc (encProd encNat encNat) (sk.desc, (sk.αNat, sk.xNat))
  inj' a b h := by
    have hp := (encProd P.G₀.encDesc (encProd encNat encNat)).injective h
    rcases a with ⟨d₁, a₁, x₁⟩
    rcases b with ⟨d₂, a₂, x₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl⟩
    rfl

/-- Deterministic pairing-group key-pair constructor from sampled scalars `(α, x)`. -/
@[expose] def weakKeyGenPair (P : PairingGroupFamily) (d : P.G₀.Desc) (α x : ℕ) :
    PublicKey P × SecretKey P :=
  let g₀Word := P.G₀.smul (d, α, P.G₀.encode d (P.G₀.generator d))
  let uWord := P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d))
  (⟨d, g₀Word, uWord⟩, ⟨d, α, x⟩)

/-- Sample a Weak Boneh–Boyen key pair `(pk, sk)` at security parameter `n` and group parameters
`d`: draw `α ∈ {1, …, q - 1}` and `x mod q`, setting `g₀' = α • g₀` and `u = x • g₁`. -/
@[expose] noncomputable def weakKeyGen (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (PublicKey P × SecretKey P) := do
  let α ← sampleUnitExp P.G₀ n d
  let x ← P.G₀.sampleExp n d
  return weakKeyGenPair P d α x

private theorem computableInPolyTime_weakKeyGenPair (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => weakKeyGenPair P p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat)
      (encProd (encPublicKey P) (encSecretKey P)) := by
  let encIn := encProd (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hd : ComputableInPolyTime (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => p.1.1.2)
      encIn P.G₀.encDesc := hid.fst'.fst'.snd'
  have hα : ComputableInPolyTime (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => p.1.2)
      encIn encNat := hid.fst'.snd'
  have hx : ComputableInPolyTime (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => p.2)
      encIn encNat := hid.snd'
  have hg₀ := P.G₀.computableInPolyTime_smul_comp hd hα
    (P.G₀.computableInPolyTime_encode_generator hd)
  have hg₁ := P.G₁.toFamily.computableInPolyTime_smul_comp hd hx
    (P.G₁.toFamily.computableInPolyTime_encode_generator hd)
  have hpk : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ =>
        (weakKeyGenPair P p.1.1.2 p.1.2 p.2).1) encIn (encPublicKey P) :=
    (hd.prod (hg₀.prod hg₁)).of_enc_eq fun _ => rfl
  have hsk : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ =>
        (weakKeyGenPair P p.1.1.2 p.1.2 p.2).2) encIn (encSecretKey P) :=
    (hd.prod (hα.prod hx)).of_enc_eq fun _ => rfl
  exact hpk.prod hsk

theorem isPPTOn_weakKeyGen (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd (encPublicKey P) (encSecretKey P))
      (fun input => weakKeyGen P input.1 input.2) := by
  have hunit := isPPTOn_sampleUnitExp P.G₀
    (ComputableInPolyTime.fst encUnary P.G₀.encDesc)
    (ComputableInPolyTime.snd encUnary P.G₀.encDesc)
  have hexp : IsPPTOn (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat
      (fun p => P.G₀.sampleExp p.1.1 p.1.2) :=
    P.G₀.isPPTOn_sampleExp
      ((ComputableInPolyTime.fst encUnary P.G₀.encDesc).comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.snd encUnary P.G₀.encDesc).comp (ComputableInPolyTime.fst _ _))
  unfold weakKeyGen
  exact hunit.bind_with (hexp.bind_with (computableInPolyTime_weakKeyGenPair P).isPPTOn)

/-- Deterministic word-level Weak Boneh–Boyen signing algorithm: returns `((x + m)⁻¹ * α) • g₀`
when `x + m ≢ 0 (mod q)` and `0` otherwise. -/
@[expose] def weakSignWord (P : PairingGroupFamily) (sk : SecretKey P) (m : ℕ) : List Bool :=
  let q := P.G₀.order sk.desc
  let denom := (sk.xNat + m) % q
  if denom = 0 then P.G₀.encode sk.desc 0
  else
    let inv := BinaryGcd.modInv denom q
    P.G₀.smul (sk.desc, (inv * sk.αNat) % q, P.G₀.encode sk.desc (P.G₀.generator sk.desc))

theorem computableInPolyTime_weakSignWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : SecretKey P × ℕ => weakSignWord P p.1 p.2)
      (encProd (encSecretKey P) encNat) encBits := by
  let encIn := encProd (encSecretKey P) encNat
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hraw : ComputableInPolyTime (fun p : SecretKey P × ℕ => (p.1.desc, (p.1.αNat, p.1.xNat)))
      encIn (encProd P.G₀.encDesc (encProd encNat encNat)) :=
    (ComputableInPolyTime.of_eq (f := fun sk : SecretKey P => (sk.desc, (sk.αNat, sk.xNat)))
      (encIn := encSecretKey P) (encOut := encProd P.G₀.encDesc (encProd encNat encNat))
      fun _ => rfl).comp hid.fst'
  have hd := hraw.fst'
  have hα := hraw.snd'.fst'
  have hx := hraw.snd'.snd'
  have hm := hid.snd'
  have hq := P.G₀.computableInPolyTime_order_comp hd
  have hdenom := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hx hm) hq
  have hexp := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_modInv' hdenom hq) hα) hq
  have hzero : ComputableInPolyTime (fun p : SecretKey P × ℕ => P.G₀.encode p.1.desc 0)
      encIn encBits := by
    have heq : (fun p : SecretKey P × ℕ => P.G₀.encode p.1.desc 0) =
        fun p => P.G₀.smul (p.1.desc, P.G₀.order p.1.desc,
          P.G₀.encode p.1.desc (P.G₀.generator p.1.desc)) := by
      funext p
      rw [P.G₀.smul_encode, ZMod.natCast_self, zero_smul]
    rw [heq]
    exact P.G₀.computableInPolyTime_smul_comp hd hq (P.G₀.computableInPolyTime_encode_generator hd)
  have hnonzero := P.G₀.computableInPolyTime_smul_comp hd hexp
    (P.G₀.computableInPolyTime_encode_generator hd)
  exact (ComputableInPolyTime.decide_eq' hdenom (ComputableInPolyTime.const 0)).ite_decide
    hzero hnonzero

theorem weakSignWord_eq_encode_weakSignVal (P : PairingGroupFamily) (sk : SecretKey P) (m : ℕ) :
    weakSignWord P sk m =
      P.G₀.encode sk.desc
        (weakSignVal ((sk.αNat : ZMod (P.G₀.order sk.desc)) • P.G₀.generator sk.desc)
          (sk.xNat : ZMod (P.G₀.order sk.desc)) m) := by
  have hq : (P.G₀.order sk.desc).Prime := P.G₀.prime_order sk.desc
  have hpos : 0 < P.G₀.order sk.desc := hq.pos
  unfold weakSignWord weakSignVal
  dsimp only
  split_ifs with h0
  · have hz : (sk.xNat : ZMod (P.G₀.order sk.desc)) + (m : ZMod (P.G₀.order sk.desc)) = 0 := by
      rw [← Nat.cast_add]
      exact (ZMod.natCast_eq_zero_iff (sk.xNat + m) (P.G₀.order sk.desc)).mpr
        (Nat.dvd_of_mod_eq_zero h0)
    rw [hz, inv_zero, zero_smul]
  · rw [P.G₀.smul_encode, ZMod.natCast_mod, Nat.cast_mul, smul_smul]
    have hlt : (sk.xNat + m) % P.G₀.order sk.desc < P.G₀.order sk.desc := Nat.mod_lt _ hpos
    have hpos_d : 0 < (sk.xNat + m) % P.G₀.order sk.desc := Nat.pos_of_ne_zero h0
    have hcop : Nat.Coprime ((sk.xNat + m) % P.G₀.order sk.desc) (P.G₀.order sk.desc) :=
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos_d hlt)).symm
    have hinv : (BinaryGcd.modInv ((sk.xNat + m) % P.G₀.order sk.desc) (P.G₀.order sk.desc) :
          ZMod (P.G₀.order sk.desc)) =
        ((sk.xNat : ZMod (P.G₀.order sk.desc)) + (m : ZMod (P.G₀.order sk.desc)))⁻¹ := by
      rw [BinaryGcd.modInv_eq_zmod_inv_val hpos hcop, ZMod.natCast_zmod_val, ZMod.natCast_mod,
        Nat.cast_add]
    rw [hinv]

/-- Deterministic word-level Weak Boneh–Boyen verification algorithm: checks `σWord` and
`pk.g₀Word` encode `G₀` elements and `e(σ, u + m • g₁) = e(g₀', g₁)`. -/
@[expose] def weakVerifyWord (P : DecodablePairingGroupFamily)
    (pk : PublicKey P.toPairingGroupFamily) (m : ℕ) (σWord : List Bool) : Bool :=
  P.isElem₀ (pk.desc, σWord) && P.isElem₀ (pk.desc, pk.g₀Word) &&
    (P.pairEncoded (pk.desc, σWord,
      P.G₁.add (pk.desc, pk.uWord,
        P.G₁.smul (pk.desc, m, P.G₁.encode pk.desc (P.G₁.generator pk.desc)))) ==
      P.pairEncoded (pk.desc, pk.g₀Word, P.G₁.encode pk.desc (P.G₁.generator pk.desc)))

private theorem bool_and_eq_ite (a b : Bool) : (a && b) = if a = true then b else false := by
  cases a <;> rfl

theorem computableInPolyTime_weakVerifyWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime (fun p : (PublicKey P.toPairingGroupFamily × ℕ) × List Bool =>
      weakVerifyWord P p.1.1 p.1.2 p.2)
      (encProd (encProd (encPublicKey P.toPairingGroupFamily) encNat) encBits) encBool := by
  let encIn := encProd (encProd (encPublicKey P.toPairingGroupFamily) encNat) encBits
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hpk := (ComputableInPolyTime.of_eq
    (f := fun pk : PublicKey P.toPairingGroupFamily => (pk.desc, (pk.g₀Word, pk.uWord)))
    (encIn := encPublicKey P.toPairingGroupFamily)
    (encOut := encProd P.G₀.encDesc (encProd encBits encBits)) fun _ => rfl).comp hid.fst'.fst'
  have hd := hpk.fst'
  have hg₀ := hpk.snd'.fst'
  have hu := hpk.snd'.snd'
  have hm := hid.fst'.snd'
  have hσ := hid.snd'
  have he1 := P.computableInPolyTime_isElem₀_app hd hσ
  have he2 := P.computableInPolyTime_isElem₀_app hd hg₀
  have hrhs_g₁ := P.G₁.toFamily.computableInPolyTime_encode_generator hd
  have hmg₁ := P.G₁.toFamily.computableInPolyTime_smul_comp hd hm hrhs_g₁
  have husum := P.G₁.toFamily.computableInPolyTime_add_comp hd hu hmg₁
  have hpairL := P.computableInPolyTime_pairEncoded.comp (hd.prod (hσ.prod husum))
  have hpairR := P.computableInPolyTime_pairEncoded.comp (hd.prod (hg₀.prod hrhs_g₁))
  unfold weakVerifyWord
  have h12 : ComputableInPolyTime (fun p : (PublicKey P.toPairingGroupFamily × ℕ) × List Bool =>
      P.isElem₀ (p.1.1.desc, p.2) && P.isElem₀ (p.1.1.desc, p.1.1.g₀Word)) encIn encBool :=
    ComputableInPolyTime.of_enc_eq
      ((ComputableInPolyTime.decide_eq' he1 (ComputableInPolyTime.const true)).ite_decide
        he2 (ComputableInPolyTime.const false))
      fun p => congrArg encBool (bool_and_eq_ite _ _)
  exact ComputableInPolyTime.of_enc_eq
    ((ComputableInPolyTime.decide_eq' h12 (ComputableInPolyTime.const true)).ite_decide
      (ComputableInPolyTime.beq hpairL hpairR) (ComputableInPolyTime.const false))
    fun p => congrArg encBool (bool_and_eq_ite _ _)

theorem weakVerifyWord_weakSignWord (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pk : PublicKey P.toPairingGroupFamily} {sk : SecretKey P.toPairingGroupFamily}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (weakKeyGen P.toPairingGroupFamily n d)).support)
    (m : ℕ) (hm : (sk.xNat + m : ZMod (P.G₀.order d)) ≠ 0) :
    weakVerifyWord P pk m (weakSignWord P.toPairingGroupFamily sk m) = true := by
  simp only [weakKeyGen, weakKeyGenPair, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  rcases hkeys with ⟨α, -, x, -, hpair⟩
  have hpk : pk = ⟨d, P.G₀.smul (d, α, P.G₀.encode d (P.G₀.generator d)),
      P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d))⟩ := congrArg Prod.fst hpair
  have hsk : sk = ⟨d, α, x⟩ := congrArg Prod.snd hpair
  subst hpk hsk
  dsimp only [weakVerifyWord]
  rw [weakSignWord_eq_encode_weakSignVal]
  have h1 : P.isElem₀ (d, P.G₀.encode d (weakSignVal ((α : ZMod (P.G₀.order d)) •
      P.G₀.generator d) (x : ZMod (P.G₀.order d)) m)) = true :=
    P.toDecodableG₀.isElem_encode d _
  have h2 : P.isElem₀ (d, P.G₀.smul (d, α, P.G₀.encode d (P.G₀.generator d))) = true := by
    rw [P.G₀.smul_encode]
    exact P.toDecodableG₀.isElem_encode d _
  simp only [h1, h2, Bool.true_and]
  simp only [P.G₀.smul_encode, P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode,
    beq_iff_eq, (P.GT.encode_injective d).eq_iff]
  have hm' : (x : ZMod (P.G₀.order d)) + (m : ZMod (P.G₀.order d)) ≠ 0 := by
    simpa [Nat.cast_add] using hm
  exact weakVerify_weakSignVal (P.pair d) ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
    (P.G₁.generator d) (x := (x : ZMod (P.G₀.order d))) (m := (m : ZMod (P.G₀.order d))) hm'

theorem eq_encode_inv_of_weakVerifyWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (α : (ZMod (P.G₀.order d))ˣ) (x : ZMod (P.G₀.order d)) (m : ℕ) (σWord : List Bool)
    (hver : weakVerifyWord P
      ⟨d, P.G₀.encode d ((α : ZMod (P.G₀.order d)) • P.G₀.generator d),
        P.G₁.encode d (x • P.G₁.generator d)⟩ m σWord = true) :
    x + (m : ZMod (P.G₀.order d)) ≠ 0 ∧
      σWord = P.G₀.encode d (((x + (m : ZMod (P.G₀.order d)))⁻¹ * (α : ZMod (P.G₀.order d))) •
        P.G₀.generator d) := by
  let q := P.G₀.order d
  simp only [weakVerifyWord, Bool.and_eq_true, beq_iff_eq] at hver
  rcases hver with ⟨⟨hσElem, -⟩, hpair⟩
  obtain ⟨σ, hdec⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem (d := d) (w := σWord) hσElem
  let σ' : P.G₀.Carrier d := σ
  have hσEq : σWord = P.G₀.encode d σ' := hdec.2.symm
  rw [hσEq] at hpair
  rw [P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode, P.pairEncoded_encode,
    (P.GT.encode_injective d).eq_iff] at hpair
  obtain ⟨s, hs_gen⟩ := P.G₀.smul_generator_surjective d σ'
  rw [← hs_gen] at hpair hσEq
  simp only [map_smul, LinearMap.smul_apply, ← add_smul, smul_smul, P.pair_generator] at hpair
  have hscalar : (x + (m : ZMod q)) * s = (α : ZMod q) :=
    P.GT.toFamily.smul_generator_injective d hpair
  have hne : x + (m : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hscalar
    exact α.ne_zero hscalar.symm
  have hs : s = (x + (m : ZMod q))⁻¹ * (α : ZMod q) := by
    have hmul := congrArg ((x + (m : ZMod q))⁻¹ * ·) hscalar
    simp only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at hmul
    exact hmul
  exact ⟨hne, by rw [hσEq, hs]⟩

/-! ### Weak chosen-message attack experiment -/

/-- A two-stage weak chosen-message forger: `commit n d` outputs a list of chosen messages
`msgs : List ℕ` and state `st`, and `forge n pk sigs st` outputs a candidate `(m*, σ*)`. -/
structure WeakForger (P : PairingGroupFamily) where
  /-- Private state passed from the commit stage to the forgery stage. -/
  State : Type
  /-- Bit-string encoding of the forger's state. -/
  encState : State ↪ List Bool
  /-- First stage: select chosen messages and state given `(n, d)`. -/
  commit : ℕ → P.G₀.Desc → ProbComp (List ℕ × State)
  /-- Second stage: output a forgery `(m*, σ*)` given `(n, pk, sigs, st)`. -/
  forge : ℕ → PublicKey P → List (List Bool) → State → ProbComp (ℕ × List Bool)

/-- Uniform strict-PPT predicate on two-stage weak chosen-message forgers. -/
@[expose] def WeakForger.IsPPT {P : PairingGroupFamily} (A : WeakForger P) : Prop :=
  IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd (encList encNat) A.encState)
      (fun input => A.commit input.1 input.2) ∧
    IsPPTOn (encProd encUnary (encProd (encPublicKey P) (encProd (encList encBits) A.encState)))
      (encProd encNat encBits) (fun input => A.forge input.1 input.2.1 input.2.2.1 input.2.2.2)

/-- The Weak-CMA experiment (`weakCmaExperiment`): draw `d ← setup n`, run `A.commit n d` to obtain
`msgs`, generate `(pk, sk) ← weakKeyGen`, sign every message in `msgs`, run `A.forge`, and accept
when `m*` is fresh modulo `P.G₀.order d` and verifies under `pk`. -/
@[expose] noncomputable def weakCmaExperiment (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P.toPairingGroupFamily) (n : ℕ) : Game := do
  let d ← setup n
  let (msgs, st) ← ProbComp.eval (A.commit n d)
  let (pk, sk) ← ProbComp.eval (weakKeyGen P.toPairingGroupFamily n d)
  let sigs := msgs.map (weakSignWord P.toPairingGroupFamily sk)
  let (mStar, σWord) ← ProbComp.eval (A.forge n pk sigs st)
  return decide ((∀ m ∈ msgs, (m : ZMod (P.G₀.order d)) ≠ (mStar : ZMod (P.G₀.order d))) ∧
    weakVerifyWord P pk mStar σWord = true)

/-- Alias for `weakCmaExperiment`. -/
noncomputable abbrev weakCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P.toPairingGroupFamily) (n : ℕ) : Game :=
  weakCmaExperiment P setup A n

/-- Weak chosen-message unforgeability (`WeakCMA`): every uniform strict-PPT two-stage forger
wins `weakCmaGame` with negligible probability. -/
@[expose] def WeakCMA (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ A : WeakForger P.toPairingGroupFamily, A.IsPPT →
    Negligible fun n => Game.succProbability (weakCmaGame P setup A n)

/-! ### The `q`-SDH reduction -/

private def qsdhFindZero (P : PairingGroupFamily) (d : P.G₀.Desc) (powers : List (List Bool))
    (msgs : List ℕ) : Option ℕ :=
  let g₀Word := powers.getD 0 []
  let u₀Word := powers.getD 1 []
  let zeroWord := P.G₀.encode d 0
  msgs.find? fun m => P.G₀.add (d, u₀Word, P.G₀.smul (d, m, g₀Word)) == zeroWord

private def qsdhSimSignatures (P : PairingGroupFamily) (cap : ℕ) (d : P.G₀.Desc)
    (powers : List (List Bool)) (f : List ℕ) (msgs : List ℕ) : List (List Bool) :=
  let q := P.G₀.order d
  msgs.map fun m => polyEvalG₀ P.G₀ cap d powers (polyDivLinear q m f).1

private def qsdhFinish (P : PairingGroupFamily) (cap : ℕ) (d : P.G₀.Desc)
    (powers : List (List Bool)) (f : List ℕ) (mStar : ℕ) (σWord : List Bool) : ℕ × List Bool :=
  let q := P.G₀.order d
  let divRes := polyDivLinear q mStar f
  let qStarVal := polyEvalG₀ P.G₀ cap d powers divRes.1
  let negQStar := P.G₀.smul (d, q - 1, qStarVal)
  let diff := P.G₀.add (d, σWord, negQStar)
  (mStar, P.G₀.smul (d, BinaryGcd.modInv divRes.2 q, diff))

/-- Direct uniform `q`-SDH reduction from a two-stage Weak-CMA forger `A`, bounded by `deg n`. -/
noncomputable def qsdhAdversary (P : PairingGroupFamily) (deg : ℕ → ℕ) (A : WeakForger P)
    (n : ℕ) (inp : QSDHInput P) : ProbComp (ℕ × List Bool) := do
  let (msgs, st) ← A.commit n inp.desc
  if deg n < msgs.length then
    return (0, [])
  else
    match qsdhFindZero P inp.desc inp.powers msgs with
    | some m => return (m + 1, inp.powers.getD 0 [])
    | none =>
      let β ← sampleUnitExp P.G₀ n inp.desc
      let q := P.G₀.order inp.desc
      let cap := g₀EncodeBound P.G₀ inp.desc
      let f := polyProd q β msgs
      let g₀Word := polyEvalG₀ P.G₀ cap inp.desc inp.powers f
      let sigs := qsdhSimSignatures P cap inp.desc inp.powers f msgs
      let pkSim : PublicKey P := ⟨inp.desc, g₀Word, inp.uWord⟩
      let (mStar, σWord) ← A.forge n pkSim sigs st
      return qsdhFinish P cap inp.desc inp.powers f mStar σWord

private theorem computableInPolyTime_qsdhFindZero (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : (P.G₀.Desc × List (List Bool)) × List ℕ =>
      qsdhFindZero P p.1.1 p.1.2 p.2)
      (encProd (encProd P.G₀.encDesc (encList encBits)) (encList encNat))
      (encSilentOption encNat) := by
  let encIn := encProd (encProd P.G₀.encDesc (encList encBits)) (encList encNat)
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hzero : ComputableInPolyTime (fun d : P.G₀.Desc => P.G₀.encode d 0)
      P.G₀.encDesc encBits := by
    have heq : (fun d : P.G₀.Desc => P.G₀.encode d 0) =
        fun d => P.G₀.smul (d, P.G₀.order d, P.G₀.encode d (P.G₀.generator d)) := by
      funext d
      rw [P.G₀.smul_encode, ZMod.natCast_self, zero_smul]
    rw [heq]
    fun_prop
  have hg₀ : ComputableInPolyTime (fun x : P.G₀.Desc × List (List Bool) => x.2.getD 0 [])
      (encProd P.G₀.encDesc (encList encBits)) encBits :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const 0) []
  have hu₀ : ComputableInPolyTime (fun x : P.G₀.Desc × List (List Bool) => x.2.getD 1 [])
      (encProd P.G₀.encDesc (encList encBits)) encBits :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const 1) []
  have hpar : ComputableInPolyTime
      (fun x : (P.G₀.Desc × List (List Bool)) × List ℕ =>
        (x.1.1, (x.1.2.getD 0 [], (x.1.2.getD 1 [], P.G₀.encode x.1.1 0))))
      encIn (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))) :=
    hid.fst'.fst'.prod ((hg₀.comp hid.fst').prod ((hu₀.comp hid.fst').prod
      (hzero.comp hid.fst'.fst')))
  have htest : ComputableInPolyTime
      (fun t : (P.G₀.Desc × (List Bool × (List Bool × List Bool))) × ℕ =>
        P.G₀.add (t.1.1, t.1.2.2.1, P.G₀.smul (t.1.1, t.2, t.1.2.1)) == t.1.2.2.2)
      (encProd (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))) encNat)
      encBool := by
    let encT :=
      encProd (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))) encNat
    have ht := ComputableInPolyTime.id' (encIn := encT)
    have had := P.G₀.computableInPolyTime_add_comp ht.fst'.fst' ht.fst'.snd'.snd'.fst'
      (P.G₀.computableInPolyTime_smul_comp ht.fst'.fst' ht.snd' ht.fst'.snd'.fst')
    exact ComputableInPolyTime.beq had ht.fst'.snd'.snd'.snd'
  exact ComputableInPolyTime.findWith htest hpar hid.snd'

private theorem computableInPolyTime_qsdhSimSignatures (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (P.G₀.Desc × (ℕ × (List (List Bool) × List ℕ))) × List ℕ =>
        qsdhSimSignatures P p.1.2.1 p.1.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encProd
        (encProd P.G₀.encDesc (encProd encUnary (encProd (encList encBits) (encList encNat))))
        (encList encNat))
      (encList encBits) := by
  let encP :=
    encProd P.G₀.encDesc (encProd encUnary (encProd (encList encBits) (encList encNat)))
  have hmap : ComputableInPolyTime
      (fun t : (P.G₀.Desc × (ℕ × (List (List Bool) × List ℕ))) × ℕ =>
        polyEvalG₀ P.G₀ t.1.2.1 t.1.1 t.1.2.2.1
          (polyDivLinear (P.G₀.order t.1.1) t.2 t.1.2.2.2).1)
      (encProd encP encNat) encBits := by
    have ht := ComputableInPolyTime.id' (encIn := encProd encP encNat)
    have hdiv := computableInPolyTime_polyDivLinear.comp
      (((P.G₀.computableInPolyTime_order_comp ht.fst'.fst').prod ht.snd').prod
        ht.fst'.snd'.snd'.snd')
    exact (computableInPolyTime_polyEvalG₀ P.G₀).comp
      (ht.fst'.fst'.prod (ht.fst'.snd'.fst'.prod (ht.fst'.snd'.snd'.fst'.prod hdiv.fst')))
  exact ComputableInPolyTime.mapWith hmap (ComputableInPolyTime.fst encP (encList encNat))
    (ComputableInPolyTime.snd encP (encList encNat))

private theorem computableInPolyTime_qsdhFinish (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : ((P.G₀.Desc × (ℕ × (List (List Bool) × List ℕ))) × (ℕ × List Bool)) =>
        qsdhFinish P p.1.2.1 p.1.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
      (encProd
        (encProd P.G₀.encDesc (encProd encUnary (encProd (encList encBits) (encList encNat))))
        (encProd encNat encBits))
      (encProd encNat encBits) := by
  let encIn :=
    encProd (encProd P.G₀.encDesc (encProd encUnary (encProd (encList encBits) (encList encNat))))
      (encProd encNat encBits)
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hd := hid.fst'.fst'
  have hcap := hid.fst'.snd'.fst'
  have hpow := hid.fst'.snd'.snd'.fst'
  have hf := hid.fst'.snd'.snd'.snd'
  have hm := hid.snd'.fst'
  have hσ := hid.snd'.snd'
  have hq := P.G₀.computableInPolyTime_order_comp hd
  have hdiv := computableInPolyTime_polyDivLinear.comp ((hq.prod hm).prod hf)
  have hqstar := (computableInPolyTime_polyEvalG₀ P.G₀).comp
    (hd.prod (hcap.prod (hpow.prod hdiv.fst')))
  have hneg := P.G₀.computableInPolyTime_smul_comp hd
    (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.const 1)) hqstar
  have hdiff := P.G₀.computableInPolyTime_add_comp hd hσ hneg
  have hinv := ComputableInPolyTime.binary_modInv' hdiv.snd' hq
  exact hm.prod (P.G₀.computableInPolyTime_smul_comp hd hinv hdiff)

private theorem computableInPolyTime_qsdhInputRaw (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : QSDHInput P => (x.desc, (x.powers, x.uWord)))
      (encQSDHInput P) (encProd P.G₀.encDesc (encProd (encList encBits) encBits)) :=
  ComputableInPolyTime.of_eq
    (encIn := encQSDHInput P) (encOut := encProd P.G₀.encDesc (encProd (encList encBits) encBits))
    fun _ => rfl

private theorem isPPTOn_qsdhNoneBranch (P : PairingGroupFamily) (A : WeakForger P)
    (hforge : IsPPTOn
      (encProd encUnary (encProd (encPublicKey P) (encProd (encList encBits) A.encState)))
      (encProd encNat encBits)
      (fun input => A.forge input.1 input.2.1 input.2.2.1 input.2.2.2)) :
    IsPPTOn (encProd (encProd encUnary (encQSDHInput P)) (encProd (encList encNat) A.encState))
      (encProd encNat encBits)
      (fun p => do
        let β ← sampleUnitExp P.G₀ p.1.1 p.1.2.desc
        let q := P.G₀.order p.1.2.desc
        let cap := g₀EncodeBound P.G₀ p.1.2.desc
        let f := polyProd q β p.2.1
        let g₀Word := polyEvalG₀ P.G₀ cap p.1.2.desc p.1.2.powers f
        let sigs := qsdhSimSignatures P cap p.1.2.desc p.1.2.powers f p.2.1
        let pkSim : PublicKey P := ⟨p.1.2.desc, g₀Word, p.1.2.uWord⟩
        let (mStar, σWord) ← A.forge p.1.1 pkSim sigs p.2.2
        return qsdhFinish P cap p.1.2.desc p.1.2.powers f mStar σWord) := by
  let encCtx := encProd (encProd encUnary (encQSDHInput P)) (encProd (encList encNat) A.encState)
  have hctx := ComputableInPolyTime.id' (encIn := encCtx)
  have hraw := computableInPolyTime_qsdhInputRaw P
  have hd : ComputableInPolyTime (fun p => p.1.2.desc) encCtx P.G₀.encDesc :=
    (hraw.comp hctx.fst'.snd').fst'
  have hβ := isPPTOn_sampleUnitExp P.G₀ hctx.fst'.fst' hd
  let encMid := encProd encCtx encNat
  have hm := ComputableInPolyTime.id' (encIn := encMid)
  have hd2 := hd.comp hm.fst'
  have hpow2 : ComputableInPolyTime (fun p : ((ℕ × QSDHInput P) × (List ℕ × A.State)) × ℕ =>
      p.1.1.2.powers) encMid (encList encBits) :=
    (hraw.comp hm.fst'.fst'.snd').snd'.fst'
  have hu2 : ComputableInPolyTime (fun p : ((ℕ × QSDHInput P) × (List ℕ × A.State)) × ℕ =>
      p.1.1.2.uWord) encMid encBits :=
    (hraw.comp hm.fst'.fst'.snd').snd'.snd'
  have hmsgs2 := hm.fst'.snd'.fst'
  have hst2 := hm.fst'.snd'.snd'
  have hn2 := hm.fst'.fst'.fst'
  have hq2 := P.G₀.computableInPolyTime_order_comp hd2
  have hcap2 := (computableInPolyTime_g₀EncodeBound P.G₀).comp hd2
  have hf2 := computableInPolyTime_polyProd.comp ((hq2.prod hm.snd').prod hmsgs2)
  have hg₀2 := (computableInPolyTime_polyEvalG₀ P.G₀).comp
    (hd2.prod (hcap2.prod (hpow2.prod hf2)))
  have hsigs2 := (computableInPolyTime_qsdhSimSignatures P).comp
    ((hd2.prod (hcap2.prod (hpow2.prod hf2))).prod hmsgs2)
  have hpk2 : ComputableInPolyTime
      (fun p : ((ℕ × QSDHInput P) × (List ℕ × A.State)) × ℕ =>
        (⟨p.1.1.2.desc,
          polyEvalG₀ P.G₀ (g₀EncodeBound P.G₀ p.1.1.2.desc) p.1.1.2.desc p.1.1.2.powers
            (polyProd (P.G₀.order p.1.1.2.desc) p.2 p.1.2.1),
          p.1.1.2.uWord⟩ : PublicKey P)) encMid (encPublicKey P) :=
    (hd2.prod (hg₀2.prod hu2)).of_enc_eq fun _ => rfl
  have hforgeArg : ComputableInPolyTime
      (fun p : ((ℕ × QSDHInput P) × (List ℕ × A.State)) × ℕ =>
        (p.1.1.1,
          (⟨p.1.1.2.desc,
            polyEvalG₀ P.G₀ (g₀EncodeBound P.G₀ p.1.1.2.desc) p.1.1.2.desc p.1.1.2.powers
              (polyProd (P.G₀.order p.1.1.2.desc) p.2 p.1.2.1),
            p.1.1.2.uWord⟩ : PublicKey P),
          qsdhSimSignatures P (g₀EncodeBound P.G₀ p.1.1.2.desc) p.1.1.2.desc p.1.1.2.powers
            (polyProd (P.G₀.order p.1.1.2.desc) p.2 p.1.2.1) p.1.2.1,
          p.1.2.2))
      encMid (encProd encUnary (encProd (encPublicKey P) (encProd (encList encBits) A.encState))) :=
    hn2.prod (hpk2.prod (hsigs2.prod hst2))
  have hforgeRun := IsPPTOn.preprocess hforge hforgeArg
  have hfin : ComputableInPolyTime
      (fun q : (((ℕ × QSDHInput P) × (List ℕ × A.State)) × ℕ) × (ℕ × List Bool) =>
        qsdhFinish P (g₀EncodeBound P.G₀ q.1.1.1.2.desc) q.1.1.1.2.desc q.1.1.1.2.powers
          (polyProd (P.G₀.order q.1.1.1.2.desc) q.1.2 q.1.1.2.1) q.2.1 q.2.2)
      (encProd encMid (encProd encNat encBits)) (encProd encNat encBits) := by
    have hqid := ComputableInPolyTime.id' (encIn := encProd encMid (encProd encNat encBits))
    exact (computableInPolyTime_qsdhFinish P).comp
      (((hd2.comp hqid.fst').prod ((hcap2.comp hqid.fst').prod
        ((hpow2.comp hqid.fst').prod (hf2.comp hqid.fst')))).prod hqid.snd')
  exact hβ.bind_with (hforgeRun.bind_with hfin.isPPTOn)

private theorem isPPTOn_qsdhMatchBranch (P : PairingGroupFamily) {A : WeakForger P}
    (hA : A.IsPPT) :
    IsPPTOn (encProd (encProd encUnary (encQSDHInput P)) (encProd (encList encNat) A.encState))
      (encProd encNat encBits)
      (fun p =>
        match qsdhFindZero P p.1.2.desc p.1.2.powers p.2.1 with
        | some m => pure (m + 1, p.1.2.powers.getD 0 [])
        | none => do
            let β ← sampleUnitExp P.G₀ p.1.1 p.1.2.desc
            let q := P.G₀.order p.1.2.desc
            let cap := g₀EncodeBound P.G₀ p.1.2.desc
            let f := polyProd q β p.2.1
            let g₀Word := polyEvalG₀ P.G₀ cap p.1.2.desc p.1.2.powers f
            let sigs := qsdhSimSignatures P cap p.1.2.desc p.1.2.powers f p.2.1
            let pkSim : PublicKey P := ⟨p.1.2.desc, g₀Word, p.1.2.uWord⟩
            let (mStar, σWord) ← A.forge p.1.1 pkSim sigs p.2.2
            return qsdhFinish P cap p.1.2.desc p.1.2.powers f mStar σWord) := by
  let encCtx := encProd (encProd encUnary (encQSDHInput P)) (encProd (encList encNat) A.encState)
  have hctx := ComputableInPolyTime.id' (encIn := encCtx)
  have hraw := computableInPolyTime_qsdhInputRaw P
  have hfind : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) =>
        qsdhFindZero P p.1.2.desc p.1.2.powers p.2.1)
      encCtx (encSilentOption encNat) :=
    (computableInPolyTime_qsdhFindZero P).comp
      ((((hraw.comp hctx.fst'.snd').fst').prod (hraw.comp hctx.fst'.snd').snd'.fst').prod
        hctx.snd'.fst')
  have hnoneTest : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) =>
        qsdhFindZero P p.1.2.desc p.1.2.powers p.2.1 == none) encCtx encBool :=
    ComputableInPolyTime.beq hfind (ComputableInPolyTime.const none)
  have hgetD : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) =>
        (qsdhFindZero P p.1.2.desc p.1.2.powers p.2.1).getD 0) encCtx encNat :=
    ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const 0)
  have hsome : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) =>
        ((qsdhFindZero P p.1.2.desc p.1.2.powers p.2.1).getD 0 + 1,
          p.1.2.powers.getD 0 [])) encCtx (encProd encNat encBits) := by
    have hpow := (hraw.comp hctx.fst'.snd').snd'.fst'
    exact (ComputableInPolyTime.binary_add' hgetD (ComputableInPolyTime.const 1)).prod
      (ComputableInPolyTime.listGetDWithInput hpow (ComputableInPolyTime.const 0) [])
  have hcond := IsPPTOn.cond hnoneTest (isPPTOn_qsdhNoneBranch P A hA.2) hsome.isPPTOn
  exact hcond.congr fun p => by
    cases h : qsdhFindZero P p.1.2.desc p.1.2.powers p.2.1 <;> simp

theorem isPPT_qsdhAdversary (P : PairingGroupFamily) {deg : ℕ → ℕ}
    (hdeg : ComputableInPolyTime deg encUnary encUnary) {A : WeakForger P} (hA : A.IsPPT) :
    QSDHAdversary.IsPPT (qsdhAdversary P deg A) := by
  let encIn := encProd encUnary (encQSDHInput P)
  have hraw := computableInPolyTime_qsdhInputRaw P
  have hcommit : IsPPTOn encIn (encProd (encList encNat) A.encState)
      (fun input => A.commit input.1 input.2.desc) :=
    IsPPTOn.preprocess hA.1 ((ComputableInPolyTime.fst encUnary (encQSDHInput P)).prod
      (hraw.comp (ComputableInPolyTime.snd encUnary (encQSDHInput P))).fst')
  let encCtx := encProd encIn (encProd (encList encNat) A.encState)
  have hctx := ComputableInPolyTime.id' (encIn := encCtx)
  have hdegC : ComputableInPolyTime (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) => deg p.1.1)
      encCtx encUnary := hdeg.comp hctx.fst'.fst'
  have hlenC : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) => p.2.1.length) encCtx encUnary :=
    (ComputableInPolyTime.length encNat).comp hctx.snd'.fst'
  have hguard : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) => decide (deg p.1.1 < p.2.1.length))
      encCtx encBool :=
    ComputableInPolyTime.unary_lt.comp (hdegC.prod hlenC)
  refine hcommit.bind_with ?_
  refine (IsPPTOn.cond hguard (ComputableInPolyTime.const (0, ([] : List Bool))).isPPTOn
    (isPPTOn_qsdhMatchBranch P hA)).congr fun p => ?_
  rcases p with ⟨⟨n, inp⟩, ⟨msgs, st⟩⟩
  dsimp only
  by_cases hlt : deg n < msgs.length <;> simp [hlt]

/-! ### Three-hop security proof and asymptotic theorems -/

private noncomputable def weakCmaIdealInner (P : DecodablePairingGroupFamily)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (msgs : List ℕ) (st : A.State) (α : (ZMod (P.G₀.order d))ˣ)
    (x : ZMod (P.G₀.order d)) : Game :=
  let g₀' := (α : ZMod (P.G₀.order d)) • P.G₀.generator d
  let pk : PublicKey P.toPairingGroupFamily :=
    ⟨d, P.G₀.encode d g₀', P.G₁.encode d (x • P.G₁.generator d)⟩
  let sigs := List.map (fun m : ℕ =>
    P.G₀.encode d (weakSignVal g₀' x (m : ZMod (P.G₀.order d)))) msgs
  (ProbComp.eval (A.forge n pk sigs st)).bind fun (mStar, σWord) =>
    PMF.pure (decide ((∀ m ∈ msgs, (m : ZMod (P.G₀.order d)) ≠ (mStar : ZMod (P.G₀.order d))) ∧
      weakVerifyWord P pk mStar σWord = true))

private noncomputable def weakCmaIdealExperiment (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P.toPairingGroupFamily) (n : ℕ) : Game := do
  let d ← setup n
  let (msgs, st) ← ProbComp.eval (A.commit n d)
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let x ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  weakCmaIdealInner P A n d msgs st α x

private noncomputable def qsdhIdealInner (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (A : WeakForger P) (n : ℕ) (d : P.G₀.Desc) (x : ZMod (P.G₀.order d))
    (msgs : List ℕ) (st : A.State) : PMF Bool :=
  let powers := qsdhPowers P d (deg n) x
  let uWord := P.G₁.encode d (x • P.G₁.generator d)
  if deg n < msgs.length then
    PMF.pure (decide (x + (0 : ZMod (P.G₀.order d)) ≠ 0 ∧
      ([] : List Bool) = P.G₀.encode d ((x + (0 : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)))
  else
    match qsdhFindZero P d powers msgs with
    | some m =>
      PMF.pure (decide (x + ((m + 1 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 ∧
        powers.getD 0 [] = P.G₀.encode d
          ((x + ((m + 1 : ℕ) : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)))
    | none => do
      let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
      let q := P.G₀.order d
      let cap := g₀EncodeBound P.G₀ d
      let f := polyProd q (β : ZMod q).val msgs
      let g₀Word := polyEvalG₀ P.G₀ cap d powers f
      let sigs := qsdhSimSignatures P cap d powers f msgs
      let pkSim : PublicKey P := ⟨d, g₀Word, uWord⟩
      let (mStar, σWord) ← ProbComp.eval (A.forge n pkSim sigs st)
      let res := qsdhFinish P cap d powers f mStar σWord
      return decide (x + (res.1 : ZMod q) ≠ 0 ∧
        res.2 = P.G₀.encode d ((x + (res.1 : ZMod q))⁻¹ • P.G₀.generator d))

private noncomputable def qsdhIdealExperiment (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P) (n : ℕ) : Game := do
  let d ← setup n
  let (msgs, st) ← ProbComp.eval (A.commit n d)
  let x ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  qsdhIdealInner P deg A n d x msgs st

private theorem advantage_weakCmaCommit_ideal_le (P : DecodablePairingGroupFamily)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (msgs : List ℕ) (st : A.State) :
    Game.advantage
      ((ProbComp.eval (weakKeyGen P.toPairingGroupFamily n d)).bind fun (pk, sk) =>
        (ProbComp.eval (A.forge n pk (msgs.map (weakSignWord P.toPairingGroupFamily sk)) st)).bind
          fun (mStar, σWord) =>
            PMF.pure (decide ((∀ m ∈ msgs, (m : ZMod (P.G₀.order d)) ≠
              (mStar : ZMod (P.G₀.order d))) ∧ weakVerifyWord P pk mStar σWord = true)))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
          weakCmaIdealInner P A n d msgs st α x) ≤ 2 / 2 ^ n := by
  have hrew : ((ProbComp.eval (weakKeyGen P.toPairingGroupFamily n d)).bind fun (pk, sk) =>
      (ProbComp.eval (A.forge n pk (msgs.map (weakSignWord P.toPairingGroupFamily sk)) st)).bind
        fun (mStar, σWord) =>
          PMF.pure (decide ((∀ m ∈ msgs, (m : ZMod (P.G₀.order d)) ≠
            (mStar : ZMod (P.G₀.order d))) ∧ weakVerifyWord P pk mStar σWord = true))) =
      (ProbComp.eval (sampleUnitExp P.G₀ n d)).bind fun α =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun x =>
          weakCmaIdealInner P A n d msgs st
            (zmodSubOneEquivUnit (P.G₀.order d) ((α : ZMod (P.G₀.order d - 1)) - 1))
            (x : ZMod (P.G₀.order d)) := by
    simp only [weakKeyGen, weakKeyGenPair, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun α hα => ?_
    have hr := sampleUnitExp_mem_range hα
    have hαeq := zmodSubOneEquivUnit_sub_one hr.1 hr.2
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    dsimp only [weakCmaIdealInner]
    rw [hαeq, P.G₀.smul_encode, P.G₁.smul_encode]
    have hsigs : msgs.map (weakSignWord P.toPairingGroupFamily ⟨d, α, x⟩) =
        List.map (fun m : ℕ => P.G₀.encode d (weakSignVal ((α : ZMod (P.G₀.order d)) •
          P.G₀.generator d) (x : ZMod (P.G₀.order d)) (m : ZMod (P.G₀.order d)))) msgs := by
      refine List.map_congr_left fun m _ => ?_
      exact weakSignWord_eq_encode_weakSignVal P.toPairingGroupFamily ⟨d, α, x⟩ m
    rw [hsigs]
  rw [hrew]
  have h1 := advantage_bind_sampleUnitExp_le P.G₀ n d fun α =>
    (ProbComp.eval (P.G₀.sampleExp n d)).bind fun x =>
      weakCmaIdealInner P A n d msgs st α (x : ZMod (P.G₀.order d))
  have h2 := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ) _ _
    fun α => P.G₀.advantage_bind_sampleExp_le n d (weakCmaIdealInner P A n d msgs st α)
  calc _ ≤ _ := Game.advantage_triangle _ _ _
    _ ≤ (1 : ℝ≥0) / 2 ^ n + 1 / 2 ^ n := add_le_add h1 h2
    _ = 2 / 2 ^ n := by rw [← add_div, one_add_one_eq_two]

private theorem advantage_weakCmaGame_weakCmaIdealGame_le (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P.toPairingGroupFamily) (n : ℕ) :
    Game.advantage (weakCmaGame P setup A n) (weakCmaIdealExperiment P setup A n) ≤ 2 / 2 ^ n := by
  unfold weakCmaGame weakCmaExperiment weakCmaIdealExperiment
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  refine Game.advantage_bind_le_nnreal (ProbComp.eval (A.commit n d)) _ _ fun ⟨msgs, st⟩ => ?_
  exact advantage_weakCmaCommit_ideal_le P A n d msgs st

private theorem qsdhFindZero_some_iff (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (x : ZMod (P.G₀.order d)) (msgs : List ℕ) (hle : msgs.length ≤ deg) :
    (∀ m, qsdhFindZero P d (qsdhPowers P d deg x) msgs = some m →
      x + (m : ZMod (P.G₀.order d)) = 0) ∧
    (qsdhFindZero P d (qsdhPowers P d deg x) msgs = none →
      ∀ m ∈ msgs, x + (m : ZMod (P.G₀.order d)) ≠ 0) := by
  by_cases hempty : msgs = []
  · subst hempty
    simp [qsdhFindZero]
  · have hpos : 1 ≤ deg := by
      have : 0 < msgs.length := List.length_pos_of_ne_nil hempty
      omega
    have hp0 := getD_qsdhPowers P d deg x (Nat.zero_le deg)
    have hp1 := getD_qsdhPowers P d deg x hpos
    have hpred : ∀ m : ℕ,
        (P.G₀.add (d, (qsdhPowers P d deg x).getD 1 [],
          P.G₀.smul (d, m, (qsdhPowers P d deg x).getD 0 [])) == P.G₀.encode d 0) =
          decide (x + (m : ZMod (P.G₀.order d)) = 0) := by
      intro m
      rw [hp0, hp1, pow_zero, pow_one, one_smul, P.G₀.smul_encode, P.G₀.add_encode]
      refine Bool.eq_iff_iff.mpr ?_
      rw [beq_iff_eq, decide_eq_true_eq, (P.G₀.encode_injective d).eq_iff, ← add_smul,
        ← zero_smul (ZMod (P.G₀.order d)) (P.G₀.generator d)]
      exact (P.G₀.smul_generator_injective d).eq_iff
    constructor
    · intro m hm
      unfold qsdhFindZero at hm
      have hmem := List.find?_some hm
      simpa only [hpred m, decide_eq_true_eq] using hmem
    · intro hnone m hm
      unfold qsdhFindZero at hnone
      have hfalse := List.find?_eq_none.mp hnone m hm
      rw [hpred m, decide_eq_true_eq] at hfalse
      exact hfalse

private theorem polyEvalG₀_polyDivLinear_powers (P : PairingGroupFamily) (d : P.G₀.Desc)
    (deg : ℕ) (x : ZMod (P.G₀.order d)) (f : List ℕ) (m : ℕ) (hf_len : f.length ≤ deg + 1) :
    polyEvalG₀ P.G₀ (g₀EncodeBound P.G₀ d) d (qsdhPowers P d deg x)
        (polyDivLinear (P.G₀.order d) m f).1 =
      P.G₀.encode d (polyEvalZMod (P.G₀.order d) (polyDivLinear (P.G₀.order d) m f).1 x •
        P.G₀.generator d) := by
  have hpos : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hdiv_len : (polyDivLinear (P.G₀.order d) m f).1.length ≤ deg + 1 :=
    (polyDivLinear_quot_length_le hpos f).trans hf_len
  exact polyEvalG₀_powers P.G₀ (g₀EncodeBound P.G₀ d) d
    (length_encode_le_g₀EncodeBound P.G₀ d) (qsdhPowers P d deg x) x
    (P.G₀.generator d) (polyDivLinear (P.G₀.order d) m f).1
    (fun i hi => getD_qsdhPowers P d deg x (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi hdiv_len)))

private theorem qsdhSimSignatures_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (x : ZMod (P.G₀.order d)) (msgs : List ℕ) (hle : msgs.length ≤ deg)
    (hnone : ∀ m ∈ msgs, x + (m : ZMod (P.G₀.order d)) ≠ 0)
    (β α : (ZMod (P.G₀.order d))ˣ)
    (hf_eval : polyEvalZMod (P.G₀.order d)
      (polyProd (P.G₀.order d) (β : ZMod (P.G₀.order d)).val msgs) x = (α : ZMod (P.G₀.order d))) :
    let q := P.G₀.order d
    let powers := qsdhPowers P d deg x
    let f := polyProd q (β : ZMod q).val msgs
    qsdhSimSignatures P (g₀EncodeBound P.G₀ d) d powers f msgs =
      List.map (fun m : ℕ =>
        P.G₀.encode d (weakSignVal ((α : ZMod q) • P.G₀.generator d) x (m : ZMod q))) msgs := by
  let q := P.G₀.order d
  have hpos : 0 < q := (P.G₀.prime_order d).pos
  let f := polyProd q (β : ZMod q).val msgs
  have hf_len : f.length ≤ deg + 1 := (polyProd_length_le hpos msgs).trans (Nat.succ_le_succ hle)
  refine List.map_congr_left fun m hm => ?_
  have hrem0 : (polyDivLinear q m f).2 = 0 := by
    have hev := polyEvalZMod_polyDivLinear (m := m) hpos f (-(m : ZMod q))
    have hfz : polyEvalZMod q f (-(m : ZMod q)) = 0 := by
      rw [polyEvalZMod_polyProd hpos]
      have hmem0 : (0 : ZMod q) ∈ List.map (fun m' : ℕ => -(m : ZMod q) + (m' : ZMod q)) msgs := by
        rw [List.mem_map]
        exact ⟨m, hm, neg_add_cancel _⟩
      have aux0 : ∀ l : List (ZMod q), (0 : ZMod q) ∈ l → l.prod = 0 := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons a as ih =>
          rcases List.mem_cons.mp hl with rfl | has
          · simp
          · simp [ih has]
      rw [aux0 _ hmem0, mul_zero]
    rw [hfz, neg_add_cancel, zero_mul, zero_add] at hev
    have hlt := polyDivLinear_rem_lt (m := m) hpos f
    rw [← ZMod.val_natCast_of_lt hlt, ← hev, ZMod.val_zero]
  have hq_eval : polyEvalZMod q (polyDivLinear q m f).1 x =
      (x + (m : ZMod q))⁻¹ * (α : ZMod q) := by
    have hev := polyEvalZMod_polyDivLinear (m := m) hpos f x
    rw [hf_eval, hrem0, Nat.cast_zero, add_zero] at hev
    have hmul := congrArg ((x + (m : ZMod q))⁻¹ * ·) hev
    simpa only [← mul_assoc, inv_mul_cancel₀ (hnone m hm), one_mul] using hmul.symm
  rw [polyEvalG₀_polyDivLinear_powers P d deg x f m hf_len, hq_eval]
  simp only [weakSignVal, smul_smul]

private theorem qsdhFinish_win_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (x : ZMod (P.G₀.order d)) (msgs : List ℕ) (hle : msgs.length ≤ deg)
    (β α : (ZMod (P.G₀.order d))ˣ)
    (hf_eval : polyEvalZMod (P.G₀.order d)
      (polyProd (P.G₀.order d) (β : ZMod (P.G₀.order d)).val msgs) x = (α : ZMod (P.G₀.order d)))
    (mStar : ℕ) (σWord : List Bool)
    (hfresh : ∀ m ∈ msgs, (m : ZMod (P.G₀.order d)) ≠ (mStar : ZMod (P.G₀.order d)))
    (hver : weakVerifyWord P
      ⟨d, P.G₀.encode d ((α : ZMod (P.G₀.order d)) • P.G₀.generator d),
        P.G₁.encode d (x • P.G₁.generator d)⟩ mStar σWord = true) :
    let q := P.G₀.order d
    let powers := qsdhPowers P.toPairingGroupFamily d deg x
    let f := polyProd q (β : ZMod q).val msgs
    let res := qsdhFinish P.toPairingGroupFamily (g₀EncodeBound P.G₀ d) d powers f mStar σWord
    x + (res.1 : ZMod q) ≠ 0 ∧
      res.2 = P.G₀.encode d ((x + (res.1 : ZMod q))⁻¹ • P.G₀.generator d) := by
  let q := P.G₀.order d
  have hq : q.Prime := P.G₀.prime_order d
  have hpos : 0 < q := hq.pos
  let f := polyProd q (β : ZMod q).val msgs
  have hf_len : f.length ≤ deg + 1 := (polyProd_length_le hpos msgs).trans (Nat.succ_le_succ hle)
  obtain ⟨hxne, hσ⟩ := eq_encode_inv_of_weakVerifyWord P d α x mStar σWord hver
  refine ⟨hxne, ?_⟩
  dsimp only [qsdhFinish]
  have hqstar := polyEvalG₀_polyDivLinear_powers P.toPairingGroupFamily d deg x f mStar hf_len
  have hβval : (((β : ZMod q).val : ℕ) : ZMod q) ≠ 0 := by
    rw [ZMod.natCast_zmod_val]
    exact β.ne_zero
  have hrem := polyDivLinear_polyProd_rem_ne_zero hq msgs hβval hfresh
  have hrem_spec : 0 < (polyDivLinear q mStar f).2 ∧ (polyDivLinear q mStar f).2 < q ∧
      Nat.Coprime (polyDivLinear q mStar f).2 q := by
    simpa only [f, ZMod.natCast_zmod_val] using hrem
  have hinv : (BinaryGcd.modInv (polyDivLinear q mStar f).2 q : ZMod q) =
      (((polyDivLinear q mStar f).2 : ZMod q))⁻¹ := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val hpos hrem_spec.2.2, ZMod.natCast_zmod_val]
  have hneg1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
    rw [Nat.cast_sub hpos, ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hev := polyEvalZMod_polyDivLinear (m := mStar) hpos f x
  rw [hf_eval] at hev
  have hrem0 : ((polyDivLinear q mStar f).2 : ZMod q) ≠ 0 := by
    intro hz
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hrem_spec.2.1, ZMod.val_zero] at hval
    exact absurd hval (Nat.ne_of_gt hrem_spec.1)
  have hcalc : ((polyDivLinear q mStar f).2 : ZMod q)⁻¹ *
      ((x + (mStar : ZMod q))⁻¹ * (α : ZMod q) +
        (-1) * polyEvalZMod q (polyDivLinear q mStar f).1 x) =
      (x + (mStar : ZMod q))⁻¹ := by
    rw [hev]
    field_simp [hxne, hrem0]
    ring
  rw [hσ, hqstar, P.G₀.smul_encode, P.G₀.add_encode, P.G₀.smul_encode, hinv, hneg1,
    smul_smul, ← add_smul, smul_smul, hcalc]

private theorem qsdhIdeal_none_case_le (P : DecodablePairingGroupFamily) (deg : ℕ → ℕ)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (x : ZMod (P.G₀.order d))
    (msgs : List ℕ) (st : A.State) (hle : msgs.length ≤ deg n)
    (hnone : ∀ m ∈ msgs, x + (m : ZMod (P.G₀.order d)) ≠ 0)
    (hfind : qsdhFindZero P.toPairingGroupFamily d (qsdhPowers P.toPairingGroupFamily d (deg n) x)
      msgs = none) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
        weakCmaIdealInner P A n d msgs st α x) true ≤
      qsdhIdealInner P.toPairingGroupFamily deg A n d x msgs st true := by
  let q := P.G₀.order d
  have hpos : 0 < q := (P.G₀.prime_order d).pos
  have hnotlt : ¬ deg n < msgs.length := Nat.not_lt.mpr hle
  dsimp only [qsdhIdealInner]
  simp only [hnotlt, ↓reduceIte, hfind]
  let prodVal : ZMod q := (List.map (fun m : ℕ => x + (m : ZMod q)) msgs).prod
  have hprod0 : prodVal ≠ 0 := list_map_prod_ne_zero msgs _ hnone
  let prodUnit : (ZMod q)ˣ := Units.mk0 prodVal hprod0
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulRight prodUnit)]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun β _ => ?_
  let α : (ZMod q)ˣ := β * prodUnit
  let powers := qsdhPowers P.toPairingGroupFamily d (deg n) x
  let cap := g₀EncodeBound P.G₀ d
  let f := polyProd q (β : ZMod q).val msgs
  have hf_len : f.length ≤ deg n + 1 := (polyProd_length_le hpos msgs).trans (Nat.succ_le_succ hle)
  have hf_eval : polyEvalZMod q f x = (α : ZMod q) := by
    dsimp [f, α, prodUnit, prodVal]
    rw [polyEvalZMod_polyProd hpos, ZMod.natCast_zmod_val]
  have hg₀_eq : polyEvalG₀ P.G₀ cap d powers f =
      P.G₀.encode d ((α : ZMod q) • P.G₀.generator d) := by
    rw [polyEvalG₀_powers P.G₀ cap d (length_encode_le_g₀EncodeBound P.G₀ d) powers x
      (P.G₀.generator d) f (fun i hi => getD_qsdhPowers _ _ _ _ (by omega)), hf_eval]
  have hsigs_eq :=
    qsdhSimSignatures_eq P.toPairingGroupFamily d (deg n) x msgs hle hnone β α hf_eval
  dsimp only [weakCmaIdealInner]
  rw [hg₀_eq, hsigs_eq]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun ⟨mStar, σWord⟩ _ => ?_
  have heqv : (Equiv.mulRight prodUnit) β = α := rfl
  by_cases hwin : (∀ m ∈ msgs, (m : ZMod q) ≠ (mStar : ZMod q)) ∧
      weakVerifyWord P ⟨d, P.G₀.encode d ((α : ZMod q) • P.G₀.generator d),
        P.G₁.encode d (x • P.G₁.generator d)⟩ mStar σWord = true
  · have hqsdh := qsdhFinish_win_eq P d (deg n) x msgs hle β α hf_eval mStar σWord hwin.1 hwin.2
    have hL : true = decide ((∀ m ∈ msgs, (m : ZMod q) ≠ (mStar : ZMod q)) ∧
        weakVerifyWord P ⟨d, P.G₀.encode d ((α : ZMod q) • P.G₀.generator d),
          P.G₁.encode d (x • P.G₁.generator d)⟩ mStar σWord = true) :=
      (decide_eq_true hwin).symm
    have hR : true = decide (x + (qsdhFinish P.toPairingGroupFamily (g₀EncodeBound P.G₀ d) d
          (qsdhPowers P.toPairingGroupFamily d (deg n) x) (polyProd q (β : ZMod q).val msgs)
          mStar σWord).1 ≠ 0 ∧
        (qsdhFinish P.toPairingGroupFamily (g₀EncodeBound P.G₀ d) d
          (qsdhPowers P.toPairingGroupFamily d (deg n) x) (polyProd q (β : ZMod q).val msgs)
          mStar σWord).2 = P.G₀.encode d ((x + (qsdhFinish P.toPairingGroupFamily
            (g₀EncodeBound P.G₀ d) d (qsdhPowers P.toPairingGroupFamily d (deg n) x)
            (polyProd q (β : ZMod q).val msgs) mStar σWord).1)⁻¹ • P.G₀.generator d)) :=
      (decide_eq_true ⟨hqsdh.1, hqsdh.2⟩).symm
    have hpure : ∀ b : Bool, (pure b : PMF Bool) = PMF.pure b := fun _ => rfl
    rw [heqv, hpure, PMF.pure_apply, PMF.pure_apply, ← hL, ← hR]
  · have hL : decide ((∀ m ∈ msgs, (m : ZMod q) ≠ (mStar : ZMod q)) ∧
        weakVerifyWord P ⟨d, P.G₀.encode d ((α : ZMod q) • P.G₀.generator d),
          P.G₁.encode d (x • P.G₁.generator d)⟩ mStar σWord = true) = false :=
      decide_eq_false hwin
    rw [heqv, PMF.pure_apply, hL]
    simp only [Bool.true_eq_false, ↓reduceIte]
    exact zero_le

private theorem succProbability_weakCmaIdealGame_le_qsdhIdealGame
    (P : DecodablePairingGroupFamily) (deg : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ)
    (hbound : ∀ d ∈ (setup n).support, ∀ res ∈ (ProbComp.eval (A.commit n d)).support,
      res.1.length ≤ deg n) :
    Game.succProbability (weakCmaIdealExperiment P setup A n) ≤
      Game.succProbability (qsdhIdealExperiment P.toPairingGroupFamily deg setup A n) := by
  unfold weakCmaIdealExperiment qsdhIdealExperiment
  refine Game.succProbability_mono (Cslib.Probability.PMF.bind_apply_mono_on_support
    (setup n) true fun d hd => ?_)
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun ⟨msgs, st⟩ hcommit => ?_
  have hle : msgs.length ≤ deg n := hbound d hd (msgs, st) hcommit
  change ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
      weakCmaIdealInner P A n d msgs st α x) true ≤ _
  rw [PMF.bind_comm]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun x _ => ?_
  have hfz := qsdhFindZero_some_iff P.toPairingGroupFamily d (deg n) x msgs hle
  cases hf : qsdhFindZero P.toPairingGroupFamily d (qsdhPowers P.toPairingGroupFamily d (deg n) x)
      msgs with
  | some m =>
    have hm0 := hfz.1 m hf
    have hnotlt : ¬ deg n < msgs.length := Nat.not_lt.mpr hle
    have h1 : qsdhIdealInner P.toPairingGroupFamily deg A n d x msgs st = PMF.pure true := by
      dsimp only [qsdhIdealInner]
      simp only [hnotlt, ↓reduceIte, hf]
      have hpos : 1 ≤ deg n := by
        unfold qsdhFindZero at hf
        have := List.mem_of_find?_eq_some hf
        have hlen : 0 < msgs.length := List.length_pos_of_mem this
        omega
      have hp0 := getD_qsdhPowers P.toPairingGroupFamily d (deg n) x (Nat.zero_le _)
      have hne1 : x + ((m + 1 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hm0, zero_add]
        have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
        exact one_ne_zero
      have hinv1 : ((x + ((m + 1 : ℕ) : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d) =
          P.G₀.generator d := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hm0, zero_add, inv_one, one_smul]
      rw [hp0, pow_zero, one_smul, hinv1]
      congr 1
      simp only [and_true, decide_eq_true hne1]
    rw [h1, PMF.pure_apply]
    simp only [↓reduceIte]
    exact PMF.coe_le_one _ _
  | none => exact qsdhIdeal_none_case_le P deg A n d x msgs st hle (hfz.2 hf) hf

private theorem advantage_qsdhIdealInner_le (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (A : WeakForger P) (n : ℕ) (d : P.G₀.Desc) (msgs : List ℕ) (st : A.State)
    (x : ZMod (P.G₀.order d)) :
    Game.advantage (qsdhIdealInner P deg A n d x msgs st)
      (let inp : QSDHInput P :=
        ⟨d, qsdhPowers P d (deg n) x, P.G₁.encode d (x • P.G₁.generator d)⟩
      let rest : ProbComp (ℕ × List Bool) :=
        if deg n < msgs.length then return (0, [])
        else
          match qsdhFindZero P d inp.powers msgs with
          | some m => return (m + 1, inp.powers.getD 0 [])
          | none => do
            let β ← sampleUnitExp P.G₀ n d
            let q := P.G₀.order d
            let cap := g₀EncodeBound P.G₀ d
            let f := polyProd q β msgs
            let g₀Word := polyEvalG₀ P.G₀ cap d inp.powers f
            let sigs := qsdhSimSignatures P cap d inp.powers f msgs
            let pkSim : PublicKey P := ⟨d, g₀Word, inp.uWord⟩
            let (mStar, σWord) ← A.forge n pkSim sigs st
            return qsdhFinish P cap d inp.powers f mStar σWord
      (ProbComp.eval rest).bind fun (c, σWord) =>
        PMF.pure (decide (x + (c : ZMod (P.G₀.order d)) ≠ 0 ∧
          σWord = P.G₀.encode d ((x + (c : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)))) ≤
      1 / 2 ^ n := by
  by_cases hlt : deg n < msgs.length
  · simp [qsdhIdealInner, hlt]
  · simp only [qsdhIdealInner, hlt, ↓reduceIte]
    cases hf : qsdhFindZero P d (qsdhPowers P d (deg n) x) msgs with
    | some m => simp
    | none =>
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      rw [Game.advantage_comm]
      have h1 := advantage_bind_sampleUnitExp_le P.G₀ n d fun β =>
        let q := P.G₀.order d
        let cap := g₀EncodeBound P.G₀ d
        let powers := qsdhPowers P d (deg n) x
        let f := polyProd q (β : ZMod q).val msgs
        let g₀Word := polyEvalG₀ P.G₀ cap d powers f
        let sigs := qsdhSimSignatures P cap d powers f msgs
        let pkSim : PublicKey P := ⟨d, g₀Word, P.G₁.encode d (x • P.G₁.generator d)⟩
        (ProbComp.eval (A.forge n pkSim sigs st)).bind fun ⟨mStar, σWord⟩ =>
          let res := qsdhFinish P cap d powers f mStar σWord
          PMF.pure (decide (x + (res.1 : ZMod q) ≠ 0 ∧
            res.2 = P.G₀.encode d ((x + (res.1 : ZMod q))⁻¹ • P.G₀.generator d)))
      refine le_of_eq_of_le (congrArg (fun g => Game.advantage g _) ?_) h1
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun β hβ => ?_
      have hr := sampleUnitExp_mem_range hβ
      have hβeq := zmodSubOneEquivUnit_sub_one hr.1 hr.2
      have hval : ((zmodSubOneEquivUnit (P.G₀.order d)
          ((β : ZMod (P.G₀.order d - 1)) - 1) : (ZMod (P.G₀.order d))ˣ) : ZMod (P.G₀.order d)).val =
          β := by
        rw [hβeq, ZMod.val_natCast_of_lt hr.2]
      simp only [hval]

private theorem advantage_qsdhIdealGame_qsdhGame_le (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P) (n : ℕ) :
    Game.advantage (qsdhIdealExperiment P deg setup A n)
      (qsdhGame P deg setup (qsdhAdversary P deg A) n) ≤ 1 / 2 ^ n := by
  unfold qsdhIdealExperiment qsdhGame qsdhExperiment qsdhAdversary
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  simp only [ProbComp.eval_bind, pmf_norm]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
  refine Game.advantage_bind_le_nnreal (ProbComp.eval (A.commit n d)) _ _ fun ⟨msgs, st⟩ => ?_
  refine Game.advantage_bind_le_nnreal _ _ _ fun x => ?_
  dsimp only
  exact advantage_qsdhIdealInner_le P deg A n d msgs st x

/-- Concrete security reduction: any Weak-CMA forger whose first stage outputs at most `deg n`
messages wins `weakCmaGame` with probability at most the success probability of `qsdhAdversary`
plus `3 / 2 ^ n`. -/
theorem succProbability_weakCmaGame_le (P : DecodablePairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P.toPairingGroupFamily) (n : ℕ)
    (hbound : ∀ d ∈ (setup n).support, ∀ res ∈ (ProbComp.eval (A.commit n d)).support,
      res.1.length ≤ deg n) :
    Game.succProbability (weakCmaGame P setup A n) ≤
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (qsdhAdversary P.toPairingGroupFamily deg A) n) + 3 / 2 ^ n := by
  have h1 := Game.succProbability_le_add_of_advantage_le
    (advantage_weakCmaGame_weakCmaIdealGame_le P setup A n)
  have h2 := succProbability_weakCmaIdealGame_le_qsdhIdealGame P deg setup A n hbound
  have h3 := Game.succProbability_le_add_of_advantage_le
    (advantage_qsdhIdealGame_qsdhGame_le P.toPairingGroupFamily deg setup A n)
  calc Game.succProbability (weakCmaGame P setup A n)
      ≤ Game.succProbability (weakCmaIdealExperiment P setup A n) + 2 / 2 ^ n := h1
    _ ≤ Game.succProbability (qsdhIdealExperiment P.toPairingGroupFamily deg setup A n) +
        2 / 2 ^ n := add_le_add h2 le_rfl
    _ ≤ (Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
          (qsdhAdversary P.toPairingGroupFamily deg A) n) + 1 / 2 ^ n) + 2 / 2 ^ n :=
        add_le_add h3 le_rfl
    _ = Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
          (qsdhAdversary P.toPairingGroupFamily deg A) n) + 3 / 2 ^ n := by
        rw [add_assoc, ← add_div]
        norm_num

/-- Step toward weak chosen-message unforgeability: under `QSDHHard`, any uniform strict-PPT
weak forger whose first-stage message list has polynomially bounded length `≤ deg n` succeeds with
negligible probability. -/
theorem QSDHHard.weakCma_bounded (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hqsdh : QSDHHard P.toPairingGroupFamily setup) (deg : ℕ → ℕ)
    (hdeg : PolynomiallyBounded deg) (A : WeakForger P.toPairingGroupFamily) (hA : A.IsPPT)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ res ∈ (ProbComp.eval (A.commit n d)).support,
      res.1.length ≤ deg n) :
    Negligible fun n => Game.succProbability (weakCmaGame P setup A n) := by
  unfold QSDHHard at hqsdh
  obtain ⟨c, k, hdeg_le⟩ := polynomiallyBounded_iff_le.mp hdeg
  let deg' : ℕ → ℕ := fun n => c * (n + 1) ^ k
  have hdeg'_poly : PolynomiallyBounded deg' := by dsimp [deg']; fun_prop
  have hdeg'_pt : ComputableInPolyTime deg' encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c)
      ((ComputableInPolyTime.unary_pow k).comp
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
          (ComputableInPolyTime.const 1)))
  have hq := hqsdh deg' hdeg'_poly (qsdhAdversary P.toPairingGroupFamily deg' A)
    (isPPT_qsdhAdversary P.toPairingGroupFamily hdeg'_pt hA)
  have hbound' : ∀ n, ∀ d ∈ (setup n).support, ∀ res ∈ (ProbComp.eval (A.commit n d)).support,
      res.1.length ≤ deg' n := fun n d hd res hres => (hbound n d hd res hres).trans (hdeg_le n)
  have hpow : Negligible fun n : ℕ => ((1 / 2 : ℝ≥0) ^ n) :=
    negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have hloss : Negligible fun n : ℕ => (3 / 2 ^ n : ℝ≥0) := by
    simpa only [mul_one_div, one_div_pow] using hpow.const_mul 3
  negligible using fun n => succProbability_weakCmaGame_le P deg' setup A n (hbound' n)

/-- Step toward full Boneh–Boyen signatures: under `QSDHHard` for any polynomially sized parameter
setup, the word-level Weak Boneh–Boyen signature scheme satisfies `WeakCMA`. -/
theorem QSDHHard.weakCma (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hqsdh : QSDHHard P.toPairingGroupFamily setup)
    (hsetup : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    WeakCMA P setup := by
  intro A hA
  obtain ⟨c_s, k_s, hs⟩ := hsetup
  obtain ⟨c_a, k_a, ha⟩ := hA.1.length_le
  let deg : ℕ → ℕ := fun n => c_a * (2 * n + 1 + c_s * (n + 1) ^ k_s + 1) ^ k_a
  have hdeg_poly : PolynomiallyBounded deg := by dsimp [deg]; fun_prop
  refine QSDHHard.weakCma_bounded P setup hqsdh deg hdeg_poly A hA fun n d hd res hres => ?_
  have hlen1 := length_le_length_encList encNat res.1
  have hlen2 := length_le_encProd_left (encList encNat) A.encState res
  have hlen3 := ha (n, d) res hres
  have hsd := hs n d hd
  have hpow_le : ((encProd encUnary P.G₀.encDesc (n, d)).length + 1) ^ k_a ≤
      (2 * n + 1 + c_s * (n + 1) ^ k_s + 1) ^ k_a := by
    apply Nat.pow_le_pow_left
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    omega
  exact hlen1.trans (hlen2.trans (hlen3.trans (Nat.mul_le_mul_left c_a hpow_le)))

end Cslib.Crypto.BonehBoyenSig
