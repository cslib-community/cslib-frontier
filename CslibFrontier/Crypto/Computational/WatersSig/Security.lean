/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WatersSig.Scheme
public import CslibFrontier.Crypto.Computational.WatersSig.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Waters (2005) Standard-Model Signatures: Adaptive EUF-CMA Security from CDH

This module proves asymptotic adaptive existential unforgeability (`SignatureScheme.EUFCMA`) of
the fixed-length scheme `watersSignatureScheme` under `P.G₀.CDH (fun n => PMF.pure (description n))`
(or `P.G₀.CoCDH P.G₁`) alone—with no random oracle and no auxiliary hardness assumptions—and derives
arbitrary-length `WordSignatureScheme.EUFCMA` for `watersWordScheme` (`HashAndSign.scheme`) under
both `P.G₀.CDH` and a polynomial-time collision-resistant `HashFamily H`.

The fixed-length reduction follows Waters (EUROCRYPT 2005), §7.1 (construction) and §7.2, Theorem 2
together with the immediately following paragraph (p. 125): the published Theorem 2 statement is
phrased with a concrete decisional BDH bound, whereas the immediately following paragraph notes
that an existential forgery solves CDH directly and that no artificial abort is needed. Accordingly,
`CDH.eufCma_watersSignatureScheme` formalizes that CDH claim via an abort-free integer-programming
counting reduction as an unregistered theorem/step rather than the literal decisional-BDH formula in
Theorem 2.

Source-to-Lean mapping and formalization-specific setup choices:
* Symmetric pairing (`§7.1`) ↦ `P : DecodablePairingGroupFamily` with `hSym : P.G₁ = P.G₀.self`.
* Group setup ↦ deterministic polynomial-time `description : ℕ → P.G₀.Desc` (`hDesc`) supplied as
  `fun n => PMF.pure (description n)` to `P.G₀.CDH`; `eventually_lt_order_of_cdh` shows `P.G₀.CDH`
  alone ensures `K n * m n < P.G₀.order (description n)` for all sufficiently large `n`.
* Fixed message length (`§7.1`) ↦ `n`-bit `List Bool` messages at security parameter `n` via
  `SignatureScheme` (`watersWordScheme` lifts to arbitrary `List Bool` via `HashFamily H`).
* Admitted forgers ↦ uniform strict oracle-PPT word forgers (`IsOraclePPT (encProd encBits encBits)`
  in `SignatureScheme.EUFCMA`) with asymptotic `Negligible` success probability.
* Formalization-specific setup choices: saved-coin query budget `Q n`
  (`IsOraclePPTOn.exists_savedCoins`), dyadic bounds `K n = Probability.dyadicSize n` and
  `m n = Probability.dyadicSize (2 * Q n)`, `P.G₀.sampleExp` exponent sampling, canonical word
  encoders/decoders with `watersSanitizeElem`, and a pre-sampled signing randomness bank (`bank` of
  `Q` exponents) in `watersCDHWordAdversary`.

Given any uniform strict oracle-PPT forger `adversary : Forger`, `IsOraclePPTOn.exists_savedCoins`
extracts a saved-coin replay machine with query budget `Q n` polynomial in `n`. From `hCDH`, a
trivial zero-guessing CDH adversary establishes `K n * m n < P.G₀.order (description n)` for all
sufficiently large `n`, where `K n = dyadicSize n` and `m n = dyadicSize (2 * Q n)`.

The explicit word-level CDH reduction embeds the DH challenge `(u = α • g, v = β • g)` into a
Waters public key via `(k, x', xs, y', ys)`:
* `u' = y' • g + (x' - k * m) • v` and `u_i = y_i • g + x_i • v`,
* signing queries `M` of length `n` with `F(M) ≠ 0` are answered using `BinaryGcd.modInv` as
  `(- J(M) * F(M)⁻¹) • u + r • H_W(M)` and `(- F(M)⁻¹) • u + r • g`, which matches the real signing
  distribution under the bijection `r ↦ r + α * F(M)⁻¹`,
* any fresh forgery `M*` with `F(M*) = 0` and `∀ M ∈ queried, F(M) ≠ 0` yields `(α * β) • g` via
  `cdhExtract_of_watersVerify`.

## Main results

* `Cslib.Crypto.Waters.eventually_lt_order_of_cdh`: `P.G₀.CDH` implies super-polynomial group order
  for any polynomial-time group-description family.
* `Cslib.Crypto.Waters.CDH.eufCma_watersSignatureScheme`: adaptive `SignatureScheme.EUFCMA` of
  fixed-length `watersSignatureScheme` under `P.G₀.CDH` alone (unregistered CDH step following
  Waters, EUROCRYPT 2005, §7.1 and §7.2, Theorem 2 + following paragraph, p. 125).
* `Cslib.Crypto.Waters.CoCDH.eufCma_watersSignatureScheme`: fixed-length corollary under
  `P.G₀.CoCDH P.G₁`.
* `Cslib.Crypto.Waters.CDH.eufCma_watersWordScheme`: adaptive `WordSignatureScheme.EUFCMA` of
  `watersWordScheme` under `P.G₀.CDH` and `hH : HashFamily H` (Waters, EUROCRYPT 2005, §7.1;
  [KatzLindell2020], Theorem 13.4).

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, Advances in
  Cryptology — EUROCRYPT 2005, LNCS 3494, pp. 114–127, Springer, 2005.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 13.3 (Theorem 13.4, p. 468).
-/

public section

namespace Cslib.Crypto.Waters

open Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM
open scoped ENNReal NNReal

section OrderGrowth

variable (F : PrimeOrderGroupFamily)

private noncomputable def zeroCDHAdversary : F.CDHAdversary :=
  fun _ _ _ _ => pure 0

private theorem isPPT_zeroCDHAdversary : (zeroCDHAdversary F).IsPPT := by
  dsimp only [PrimeOrderGroupFamily.CDHAdversary.IsPPT, zeroCDHAdversary]
  refine (PrimeOrderGroupFamily.computableInPolyTime_encode_zero
    (F.encCDHInput_groupParameters_polyTime ComputableInPolyTime.id')).isPPTOn.congr fun x => ?_
  simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

private theorem inv_order_le_cdhGame_zero (d : F.Desc) (n : ℕ) :
    ((F.order d : ℝ≥0))⁻¹ ≤
      Game.succProbability (F.cdhGame (fun _ => PMF.pure d) (zeroCDHAdversary F) n) := by
  dsimp only [PrimeOrderGroupFamily.cdhGame, Game.withSetup, Cslib.Crypto.cdhExperiment,
    zeroCDHAdversary]
  rw [PMF.pure_bind]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
    Game.succProbability]
  have h0 : (F.order d : ℝ≥0∞)⁻¹ ≤
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          PMF.pure (decide ((0 : F.Carrier d) = (α * β) • F.generator d))) true := by
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (0 : ZMod (F.order d)))
    simp only [PMF.uniformOfFintype_apply, ZMod.card, zero_mul, zero_smul, decide_true,
      PMF.pure_apply, ↓reduceIte, PMF.bind_const, mul_one, le_refl]
  ennreal_to_nnreal at h0
  exact h0

/-- Under `F.CDH (fun n => PMF.pure (description n))`, the group order `F.order (description n)`
eventually exceeds any positive polynomially bounded natural-number function `bound n`. -/
theorem eventually_lt_order_of_cdh {description : ℕ → F.Desc}
    (hCDH : F.CDH fun n => PMF.pure (description n))
    {bound : ℕ → ℕ} (hbound : PolynomiallyBounded bound) :
    ∀ᶠ n in Filter.atTop, bound n < F.order (description n) := by
  have hneg : Negligible fun n => ((F.order (description n) : ℝ≥0))⁻¹ :=
    negligible_of_le (hCDH (zeroCDHAdversary F) (isPPT_zeroCDHAdversary F))
      fun n => inv_order_le_cdhGame_zero F (description n) n
  have hpoly : PolynomiallyBounded fun n => bound n + 1 := hbound.add (.const 1)
  have hev := hneg.eventually_le_inv_polynomial hpoly fun _ => Nat.succ_pos _
  filter_upwards [hev] with n hn
  have hord : (0 : ℝ) < F.order (description n) := by exact_mod_cast (F.prime_order _).pos
  have h1 : (1 : ℝ) / (F.order (description n) : ℝ) ≤ 1 / (bound n + 1 : ℝ) := by
    simpa [one_div] using hn
  have h2 : (bound n + 1 : ℝ) ≤ F.order (description n) :=
    (one_div_le_one_div hord (by positivity)).mp h1
  exact_mod_cast (by linarith : (bound n : ℝ) < F.order (description n))

end OrderGrowth

/-! ### Clamped natural Waters sums and polytime word arithmetic -/

private def watersFNatSumClampStep (cap : ℕ) (acc : ℕ) (p : Bool × ℕ) : ℕ :=
  if p.1 then min (acc + min p.2 cap) cap else acc

private def watersFNatSumClamp (m x' : ℕ) (xs : List ℕ) (msg : List Bool) : ℕ :=
  let cap := (xs.length + 1) * m
  (msg.zip xs).foldl (watersFNatSumClampStep cap) (min x' cap)

private theorem foldl_waters_add_init {α : Type} (f : α → ℕ) (cond : α → Bool) (l : List α)
    (init : ℕ) :
    l.foldl (fun acc p => if cond p then acc + f p else acc) init =
      init + l.foldl (fun acc p => if cond p then acc + f p else acc) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    cases cond a
    · exact ih init
    · simp only [↓reduceIte, zero_add]
      rw [ih (init + f a), ih (f a)]
      omega

private theorem foldl_watersFNatSumClamp_eq {m cap : ℕ} (hmcap : m ≤ cap) (msg : List Bool) :
    ∀ (xs : List ℕ) (init : ℕ),
      (∀ x ∈ xs, x < m) → init + xs.length * m ≤ cap →
      (msg.zip xs).foldl (watersFNatSumClampStep cap) init =
        init + (msg.zip xs).foldl (fun acc p => if p.1 then acc + p.2 else acc) 0 := by
  induction msg with
  | nil => intro xs init _ _; simp
  | cons b msg ih =>
    intro xs init hxs hle
    cases xs with
    | nil => simp
    | cons x xs =>
      have hx : x < m := hxs x List.mem_cons_self
      have hxs' : ∀ y ∈ xs, y < m := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      simp only [List.length_cons, Nat.succ_mul] at hle
      simp only [List.zip_cons_cons, List.foldl_cons, watersFNatSumClampStep]
      cases b with
      | false => exact ih xs init hxs' (by omega)
      | true =>
        simp only [↓reduceIte]
        have hmin1 : min x cap = x := Nat.min_eq_left (hx.le.trans hmcap)
        have hmin2 : min (init + x) cap = init + x := Nat.min_eq_left (by omega)
        rw [hmin1, hmin2, ih xs (init + x) hxs' (by omega)]
        simp only [zero_add]
        rw [foldl_waters_add_init Prod.snd Prod.fst (msg.zip xs) x]
        omega

private theorem watersFNatSumClamp_eq {m x' : ℕ} (_hm : 0 < m) (hx' : x' < m) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, x < m) (msg : List Bool) :
    watersFNatSumClamp m x' xs msg = watersFNatSum x' xs msg := by
  unfold watersFNatSumClamp watersFNatSum
  have hmcap : m ≤ (xs.length + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.le_add_left m _
  have hle : x' + xs.length * m ≤ (xs.length + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  dsimp only
  rw [Nat.min_eq_left (hx'.le.trans hmcap)]
  exact foldl_watersFNatSumClamp_eq hmcap msg xs x' hxs hle

private theorem computableInPolyTime_binary_min {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => min (f a) (g a)) enc encNat :=
  (by realize_ppt : ComputableInPolyTime (fun a => if f a ≤ g a then f a else g a)
      enc encNat).of_enc_eq fun a =>
    congrArg encNat (by simp [Nat.min_def])

private theorem computableInPolyTime_watersFNatSumClamp {α : Type} {enc : α ↪ List Bool}
    {m x' : α → ℕ} {xs : α → List ℕ} {msg : α → List Bool}
    (hm : ComputableInPolyTime m enc encNat) (hx' : ComputableInPolyTime x' enc encNat)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => watersFNatSumClamp (m a) (x' a) (xs a) (msg a)) enc encNat := by
  let cap (a : α) : ℕ := ((xs a).length + 1) * m a
  have hcap : ComputableInPolyTime cap enc encNat := by realize_ppt [cap]
  have hinit : ComputableInPolyTime (fun a => min (x' a) (cap a)) enc encNat :=
    computableInPolyTime_binary_min hx' hcap
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × Bool × ℕ => watersFNatSumClampStep q.1.1 q.1.2 q.2)
      (encProd (encProd encNat encNat) (encProd encBool encNat)) encNat := by
    let Es := encProd (encProd encNat encNat) (encProd encBool encNat)
    have hbr := computableInPolyTime_binary_min (enc := Es)
      (f := fun q : (ℕ × ℕ) × Bool × ℕ => q.1.2 + min q.2.2 q.1.1)
      (g := fun q : (ℕ × ℕ) × Bool × ℕ => q.1.1)
      ((by realize_ppt : ComputableInPolyTime (fun q : (ℕ × ℕ) × Bool × ℕ => q.1.2)
          Es encNat).binary_add'
        (computableInPolyTime_binary_min (by realize_ppt) (by realize_ppt)))
      (by realize_ppt)
    exact ((by realize_ppt : ComputableInPolyTime (fun q : (ℕ × ℕ) × Bool × ℕ => q.2.1)
        Es encBool).ite hbr (by realize_ppt)).of_enc_eq fun _ => rfl
  refine @ComputableInPolyTime.foldlWith_nat_le α (Bool × ℕ) ℕ enc (encProd encBool encNat)
    (encList (encProd encBool encNat)) encNat _ _ cap (fun a => (msg a).zip (xs a))
    (fun a => min (x' a) (cap a)) cap watersFNatSumClampStep
    hcap (by realize_ppt) hinit hcap hstep
    (fun a => Nat.min_le_right _ _) (fun a acc p _ hacc => ?_)
  dsimp only [watersFNatSumClampStep]
  split_ifs
  · exact Nat.min_le_right _ _
  · exact hacc

private theorem computableInPolyTime_watersJMod {α : Type} {enc : α ↪ List Bool}
    {y' p : α → ℕ} {ys : α → List ℕ} {msg : α → List Bool}
    (hy' : ComputableInPolyTime y' enc encNat)
    (hys : ComputableInPolyTime ys enc (encList encNat))
    (hp : ComputableInPolyTime p enc encNat)
    (hmsg : ComputableInPolyTime msg enc encBits)
    (hpPos : ∀ a, 0 < p a) :
    ComputableInPolyTime (fun a => watersJMod (y' a) (ys a) (p a) (msg a)) enc encNat := by
  let stepFn (pVal acc : ℕ) (t : Bool × ℕ) : ℕ := if t.1 then (acc + t.2) % pVal else acc
  refine @ComputableInPolyTime.foldlWith_nat_le α (Bool × ℕ) ℕ enc (encProd encBool encNat)
    (encList (encProd encBool encNat)) encNat _ _ p (fun a => (msg a).zip (ys a))
    (fun a => y' a % p a) p stepFn hp (by realize_ppt) (by realize_ppt) hp
    (by realize_ppt [stepFn])
    (fun a => (Nat.mod_lt _ (hpPos a)).le) (fun a acc t _ hacc => ?_)
  dsimp only [stepFn]
  split_ifs
  · exact (Nat.mod_lt _ (hpPos a)).le
  · exact hacc

@[local fun_prop] private theorem computableInPolyTime_watersJMod_order
    (P : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {d : α → P.Desc} {y' : α → ℕ} {ys : α → List ℕ} {msg : α → List Bool}
    (hd : ComputableInPolyTime d enc P.encDesc)
    (hy' : ComputableInPolyTime y' enc encNat)
    (hys : ComputableInPolyTime ys enc (encList encNat))
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => watersJMod (y' a) (ys a) (P.order (d a)) (msg a))
      enc encNat :=
  computableInPolyTime_watersJMod hy' hys (P.computableInPolyTime_order.comp hd) hmsg
    fun a => (P.prime_order (d a)).pos

private def watersFMod (m k x' : ℕ) (xs : List ℕ) (p : ℕ) (msg : List Bool) : ℕ :=
  (watersFNatSumClamp m x' xs msg + (p - (k * m) % p)) % p

@[local fun_prop] private theorem computableInPolyTime_watersFMod {α : Type} {enc : α ↪ List Bool}
    {m k x' p : α → ℕ} {xs : α → List ℕ} {msg : α → List Bool}
    (hm : ComputableInPolyTime m enc encNat) (hk : ComputableInPolyTime k enc encNat)
    (hx' : ComputableInPolyTime x' enc encNat)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hp : ComputableInPolyTime p enc encNat)
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => watersFMod (m a) (k a) (x' a) (xs a) (p a) (msg a))
      enc encNat := by
  have _ := computableInPolyTime_watersFNatSumClamp hm hx' hxs hmsg
  realize_ppt [watersFMod]

private theorem watersFMod_cast_eq {p m k x' : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hx' : x' < m) (xs : List ℕ) (hxs : ∀ x ∈ xs, x < m) (msg : List Bool) :
    (watersFMod m k x' xs p msg : ZMod p) = (watersF m k x' xs msg : ZMod p) := by
  unfold watersFMod watersF
  rw [watersFNatSumClamp_eq hm hx' xs hxs msg]
  have hlt : (k * m) % p ≤ p := (Nat.mod_lt _ hp).le
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hlt, ZMod.natCast_self, ZMod.natCast_mod]
  push_cast
  ring

private theorem watersFMod_eq_zero_iff {p n K m k x' : ℕ} (hp : K * m ≤ p) (hm : 0 < m)
    (hk : k < K) (hnK : n < K) (hx' : x' < m) (xs : List ℕ) (hlen : xs.length = n)
    (hxs : ∀ x ∈ xs, x < m) (msg : List Bool) :
    watersFMod m k x' xs p msg = 0 ↔ watersF m k x' xs msg = 0 := by
  have hpPos : 0 < p :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hk) hm) hp
  have hlt : watersFMod m k x' xs p msg < p := Nat.mod_lt _ hpPos
  rw [← watersF_intCast_eq_zero_iff hp hm hk hnK hx' xs hlen hxs msg,
    ← watersFMod_cast_eq hpPos hm hx' xs hxs msg]
  have : NeZero p := ⟨hpPos.ne'⟩
  constructor
  · intro h; simp [h]
  · intro hz
    have hdvd : p ∣ watersFMod m k x' xs p msg := (ZMod.natCast_eq_zero_iff _ _).mp hz
    exact Nat.eq_zero_of_dvd_of_lt hdvd hlt

/-! ### Algebraic Waters simulator identities -/

section SimAlgebra

variable (P : DecodablePairingGroupFamily)

private theorem watersHashElem_watersSim_eq (d : P.G₀.Desc) (k m x' : ℕ)
    (β y' : ZMod (P.G₀.order d)) :
    ∀ (ys : List (ZMod (P.G₀.order d))) (xs : List ℕ) (msg : List Bool),
      ys.length = xs.length →
      watersHashElem P d
        ((y' + β * (((x' : ℕ) : ZMod (P.G₀.order d)) - (k : ZMod (P.G₀.order d)) * m)) •
          P.G₀.generator d)
        ((ys.zip xs).map fun p => (p.1 + β * (p.2 : ZMod (P.G₀.order d))) • P.G₀.generator d)
        msg =
      (watersJ y' ys msg + β * (watersF m k x' xs msg : ZMod (P.G₀.order d))) •
        P.G₀.generator d := by
  intro ys xs msg hlen
  induction msg generalizing x' y' ys xs with
  | nil =>
    simp [watersHashElem, watersJ, watersF, watersFNatSum]
  | cons b msg ih =>
    cases ys with
    | nil =>
      have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hx
      simp [watersHashElem, watersJ, watersF, watersFNatSum]
    | cons y0 ys =>
      cases xs with
      | nil => simp at hlen
      | cons x0 xs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.zip_cons_cons, List.map_cons, watersHashElem, List.foldl_cons, watersJ]
        cases b with
        | false =>
          have hstep := ih x' y' ys xs hlen
          simp only [watersHashElem, watersJ] at hstep
          simpa only [watersF, watersFNatSum, List.zip_cons_cons, List.foldl_cons,
            Bool.false_eq_true, ↓reduceIte] using hstep
        | true =>
          have hstep := ih (x' + x0) (y' + y0) ys xs hlen
          simp only [watersHashElem, watersJ] at hstep
          have hsmul : ((y' + β * ((x' : ZMod (P.G₀.order d)) - k * m)) • P.G₀.generator d +
              (y0 + β * (x0 : ZMod (P.G₀.order d))) • P.G₀.generator d) =
              ((y' + y0 + β * (((x' + x0 : ℕ) : ZMod (P.G₀.order d)) - k * m)) •
                P.G₀.generator d) := by
            rw [← add_smul]
            congr 1
            push_cast
            ring
          have hfEq : watersF m k (x' + x0) xs msg = watersF m k x' (x0 :: xs) (true :: msg) := by
            simp only [watersF, watersFNatSum, List.zip_cons_cons, List.foldl_cons, ↓reduceIte,
              zero_add]
            rw [foldl_waters_add_init Prod.snd Prod.fst (msg.zip xs) x0]
            push_cast
            ring
          simpa only [↓reduceIte, hsmul, hfEq] using hstep

end SimAlgebra

/-! ### Deterministic word-level Waters simulator and polytime certificates -/

private structure WatersSimParams where
  k : ℕ
  modM : ℕ
  xPrime : ℕ
  xs : List ℕ
  yPrime : ℕ
  ys : List ℕ

private enc_structure encWatersSimParams : WatersSimParams where
  k : encNat,
  modM : encNat,
  xPrime : encNat,
  xs : (encList encNat),
  yPrime : encNat,
  ys : (encList encNat)

private structure WatersSimCaller (P : PairingGroupFamily) where
  secParam : ℕ
  groupParameters : P.G₀.Desc
  leftWord : List Bool
  pkWord : List Bool
  uPrimeWord : List Bool
  uWords : List (List Bool)
  forgerCoins : List Bool
  params : WatersSimParams
  bank : List ℕ

private enc_structure encWatersSimCaller (P : PairingGroupFamily) : WatersSimCaller P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  leftWord : encBits,
  pkWord : encBits,
  uPrimeWord : encBits,
  uWords : (encList encBits),
  forgerCoins : encBits,
  params : encWatersSimParams,
  bank : (encList encNat)

private def watersSimReplyWord (P : DecodablePairingGroupFamily)
    (caller : WatersSimCaller P.toPairingGroupFamily) (msg : List Bool) (r : ℕ) : List Bool :=
  let d := caller.groupParameters
  let p := P.G₀.order d
  let fMod := watersFMod caller.params.modM caller.params.k caller.params.xPrime
    caller.params.xs p msg
  if fMod == 0 then []
  else
    let rMod := r % p
    let jMod := watersJMod caller.params.yPrime caller.params.ys (P.G₀.order d) msg
    let fInv := BinaryGcd.modInv fMod p
    let uSafe := watersSanitizeElem P d caller.leftWord
    let hWord := watersHashWord P d caller.uPrimeWord caller.uWords msg
    let negJFInv := (p - (jMod * fInv) % p) % p
    let negFInv := (p - fInv % p) % p
    let σ₁Word := P.G₀.add (d, P.G₀.smul (d, negJFInv, uSafe), P.G₀.smul (d, rMod, hWord))
    let σ₂Word := P.G₀.add (d, P.G₀.smul (d, negFInv, uSafe),
      P.G₀.smul (d, rMod, P.G₀.encode d (P.G₀.generator d)))
    encWatersSig ⟨σ₁Word, σ₂Word⟩

private theorem computableInPolyTime_watersSimReplyWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun q : WatersSimCaller P.toPairingGroupFamily × List Bool × ℕ =>
        watersSimReplyWord P q.1 q.2.1 q.2.2)
      (encProd (encWatersSimCaller P.toPairingGroupFamily) (encProd encBits encNat)) encBits := by
  realize_ppt [watersSimReplyWord]

private def watersSimWordStep (P : DecodablePairingGroupFamily)
    (caller : WatersSimCaller P.toPairingGroupFamily) (request : Unit × List Bool)
    (remaining : List ℕ) : List Bool × List ℕ :=
  if request.2.length == caller.secParam then
    (watersSimReplyWord P caller request.2
      (remaining.headD 0 % P.G₀.order caller.groupParameters), remaining.tail)
  else
    ([], remaining)

private theorem computableInPolyTime_watersSimWordStep (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun q : WatersSimCaller P.toPairingGroupFamily × (Unit × List Bool) × List ℕ =>
        watersSimWordStep P q.1 q.2.1 q.2.2)
      (encHandlerCall (encWatersSimCaller P.toPairingGroupFamily) (encFinEnum Unit)
        (encList encNat))
      (encProd encBits (encList encNat)) := by
  have _ := computableInPolyTime_watersSimReplyWord P
  realize_ppt [encHandlerCall, watersSimWordStep]

private theorem length_encList_tail_le {α : Type} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l.tail).length ≤ (encList enc l).length := by
  cases l with
  | nil => exact le_rfl
  | cons _ _ => simp [encList_cons]

private noncomputable def watersSimReplay (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (caller : WatersSimCaller P.toPairingGroupFamily) : ProbComp (List Bool × List ℕ) :=
  (ProbOracleComp.runState
    (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
      caller.forgerCoins (encProd encUnary encBits (caller.secParam, caller.pkWord)))
    (fun req st => pure (watersSimWordStep P caller req st))).run caller.bank

private theorem isPPTOn_watersSimReplay (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) :
    IsPPTOn (encWatersSimCaller P.toPairingGroupFamily) (encProd encBits (encList encNat))
      (watersSimReplay P machine) := by
  unfold watersSimReplay
  obtain ⟨cR, dR, hlenR⟩ := (computableInPolyTime_watersSimReplyWord P).polyBounded_length.exists_le
  let argLen (caller : WatersSimCaller P.toPairingGroupFamily) (msg : List Bool) : ℕ :=
    2 * ((encWatersSimCaller P.toPairingGroupFamily caller).length + 2 * msg.length +
      (encNat (P.G₀.order caller.groupParameters)).length + 8)
  let resources (caller : WatersSimCaller P.toPairingGroupFamily) (msg : List Bool) : ℕ :=
    cR * (argLen caller msg + 1) ^ dR
  refine IsOraclePPTOn.isPPTOn_runState machine.isOraclePPTOn_runCoins
    (prepare := fun c : WatersSimCaller P.toPairingGroupFamily =>
      (c.forgerCoins, encProd encUnary encBits (c.secParam, c.pkWord)))
    (by realize_ppt) (computableInPolyTime_watersSimWordStep P).isPPTOn
    (by realize_ppt)
    (fun _ _ => True) (fun _ => trivial) (resources := resources)
    (by realize_ppt [resources, argLen]) ?_
  intro caller request state _ result hres
  obtain rfl : result = watersSimWordStep P caller request state := by
    simpa only [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hres
  dsimp only [watersSimWordStep]
  split_ifs with hcond
  · refine ⟨trivial, ?_, ?_⟩
    · let rMod := state.headD 0 % P.G₀.order caller.groupParameters
      have hordPos : 0 < P.G₀.order caller.groupParameters := (P.G₀.prime_order _).pos
      have hrLe : (encNat rMod).length ≤ (encNat (P.G₀.order caller.groupParameters)).length :=
        length_encNat_mono (Nat.mod_lt _ hordPos).le
      refine (hlenR (caller, request.2, rMod)).trans
        (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left ?_ dR))
      dsimp only [argLen]
      enc_len
    · exact (length_encList_tail_le encNat state).trans (Nat.le_add_right _ _)
  · exact ⟨trivial, Nat.zero_le _, Nat.le_add_right _ _⟩

private def watersCDHWordFinish (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (params : WatersSimParams) (outWord : List Bool) : List Bool :=
  let p := P.G₀.order d
  let outPair := (Decoder.bits.pair Decoder.bits).decode outWord
  let sig := watersSigDecoder.decode outPair.2
  let σ₁Safe := watersSanitizeElem P d sig.sig1Word
  let σ₂Safe := watersSanitizeElem P d sig.sig2Word
  let jMod := watersJMod params.yPrime params.ys (P.G₀.order d) outPair.1
  let negJ := (p - jMod % p) % p
  P.G₀.add (d, σ₁Safe, P.G₀.smul (d, negJ, σ₂Safe))

private theorem computableInPolyTime_watersCDHWordFinish (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun q : P.G₀.Desc × WatersSimParams × List Bool =>
        watersCDHWordFinish P q.1 q.2.1 q.2.2)
      (encProd P.G₀.encDesc (encProd encWatersSimParams encBits)) encBits := by
  realize_ppt [watersCDHWordFinish]

/-! ### Key-size and query-budget bounds -/

private def watersPKLenBound (e n : ℕ) : ℕ :=
  2 * n + 6 * e + n * (2 * e + 1) + 16

private theorem length_watersPK_le_of_bound {n e : ℕ} {g1 g2 u' : List Bool} {us : List (List Bool)}
    (hg1 : g1.length ≤ e) (hg2 : g2.length ≤ e) (hu' : u'.length ≤ e)
    (husLen : us.length = n) (hus : ∀ u ∈ us, u.length ≤ e) :
    (encWatersPK ⟨n, g1, g2, u', us⟩).length ≤ watersPKLenBound e n := by
  have hlist : (encList encBits us).length ≤ n * (2 * e + 1) :=
    length_encList_le_mul encBits husLen.le fun u hu => by
      simpa only [encBits_apply] using hus u hu
  dsimp only [watersPKLenBound]
  enc_len [encWatersPK_apply]

private def watersQueryBudget (cCoins degCoins cEnc kEnc : ℕ) (n descLen : ℕ) : ℕ :=
  let e := cEnc * (descLen + 1) ^ kEnc
  cCoins * (2 * n + 2 + watersPKLenBound e n) ^ degCoins

private theorem computableInPolyTime_watersQueryBudget (P : PrimeOrderGroupFamily)
    {description : ℕ → P.Desc} (hDesc : ComputableInPolyTime description encUnary P.encDesc)
    (cCoins degCoins cEnc kEnc : ℕ) :
    ComputableInPolyTime
      (fun n => watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.encDesc (description n)).length)
      encUnary encUnary := by
  realize_ppt [watersQueryBudget, watersPKLenBound]

private theorem watersKeyPairOfExps_pk_length_le (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (cCoins degCoins cEnc kEnc : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (n a b α' : ℕ) (αs : List ℕ) (hlenαs : αs.length = n) :
    cCoins * ((encProd encUnary encBits
        (n, (watersKeyPairOfExps P n (description n) a b α' αs).1)).length + 1) ^ degCoins ≤
      watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length := by
  dsimp only [watersKeyPairOfExps]
  have he (x : ℕ) :
      (P.G₀.smul (description n, x,
        P.G₀.encode (description n) (P.G₀.generator (description n)))).length ≤
        cEnc * ((P.G₀.encDesc (description n)).length + 1) ^ kEnc := by
    rw [P.G₀.smul_encode]
    exact hlen _ _
  have hpk := length_watersPK_le_of_bound (n := n)
    (e := cEnc * ((P.G₀.encDesc (description n)).length + 1) ^ kEnc)
    (us := αs.map fun αi =>
      P.G₀.smul (description n, αi, P.G₀.encode (description n) (P.G₀.generator (description n))))
    (he a) (he b) (he α')
    (by simp [hlenαs]) (fun u hu => by
      obtain ⟨αi, _, rfl⟩ := List.mem_map.mp hu
      exact he αi)
  refine Nat.mul_le_mul_left cCoins (Nat.pow_le_pow_left ?_ degCoins)
  enc_len

/-! ### Explicit PPT word-level CDH adversary -/

private def watersSimPKWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (uWord vWord : List Bool) (k m x' y' : ℕ) (xs ys : List ℕ) : List Bool :=
  let gWord := P.G₀.encode d (P.G₀.generator d)
  let uSafe := watersSanitizeElem P d uWord
  let vSafe := watersSanitizeElem P d vWord
  let p := P.G₀.order d
  let kmMod := (k * m) % p
  let x'NegKm := (x' % p + (p - kmMod)) % p
  let u'Word := P.G₀.add (d, P.G₀.smul (d, y', gWord), P.G₀.smul (d, x'NegKm, vSafe))
  let uWords := (ys.zip xs).map fun pPair =>
    P.G₀.add (d, P.G₀.smul (d, pPair.1, gWord), P.G₀.smul (d, pPair.2, vSafe))
  encWatersPK ⟨n, uSafe, vSafe, u'Word, uWords⟩

private theorem computableInPolyTime_watersSimPKWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun q : ℕ × P.G₀.Desc × List Bool × List Bool × WatersSimParams =>
        watersSimPKWord P q.2.1 q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.k q.2.2.2.2.modM
          q.2.2.2.2.xPrime q.2.2.2.2.yPrime q.2.2.2.2.xs q.2.2.2.2.ys)
      (encProd encUnary
        (encProd P.G₀.encDesc (encProd encBits (encProd encBits encWatersSimParams))))
      encBits := by
  realize_ppt [watersSimPKWord]

private noncomputable def watersCDHWordAdversary (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc : ℕ) :
    ℕ → P.G₀.Desc × List Bool × List Bool → ProbComp (List Bool) :=
  fun n input => do
    let d := input.1
    let uWord := input.2.1
    let vWord := input.2.2
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
    let m := dyadicSize (2 * Q)
    let k ← ProbComp.sampleDyadicIndex n
    let x' ← ProbComp.sampleDyadicIndex (2 * Q)
    let xs ← (ProbComp.sampleDyadicIndex (2 * Q)).replicate n
    let y' ← P.G₀.sampleExp n d
    let ys ← (P.G₀.sampleExp n d).replicate n
    let params : WatersSimParams := ⟨k, m, x', xs, y', ys⟩
    let pkWord := watersSimPKWord P d n uWord vWord params.k params.modM params.xPrime
      params.yPrime params.xs params.ys
    let coinsLen := cCoins * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ degCoins
    let forgerCoins ← BitString.sampleList coinsLen
    let bank ← (P.G₀.sampleExp n d).replicate Q
    let caller : WatersSimCaller P.toPairingGroupFamily :=
      ⟨n, d, uWord, pkWord,
        (watersPKDecoder.decode pkWord).uPrimeWord,
        (watersPKDecoder.decode pkWord).uWords,
        forgerCoins, params, bank⟩
    let simRes ← watersSimReplay P machine caller
    return watersCDHWordFinish P d params simRes.1

private theorem isPPTOn_watersCDHWordAdversary (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {kPT : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc : ℕ) :
    IsPPTOn P.G₀.encWordCDHInput encBits (fun x =>
      watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc x.1 x.2) := by
  have _ := computableInPolyTime_watersSimPKWord P
  have _ := isPPTOn_watersSimReplay P machine
  have _ := computableInPolyTime_watersCDHWordFinish P
  have _ : IsPPTOn encUnary encNat ProbComp.sampleDyadicIndex :=
    ((Probability.isPPTOn_sampleDyadicIndex (ComputableInPolyTime.id' (encIn := encUnary))).map
      ComputableInPolyTime.unary_to_binary).congr fun _ => by simp
  have _ : ComputableInPolyTime dyadicSize encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.unary_dyadicSize
  realize_ppt [watersCDHWordAdversary, watersQueryBudget, watersPKLenBound,
    PrimeOrderGroupFamily.encWordCDHInput]

/-! ### Oracle pre-sampling and online simulation equivalences -/

private theorem iid_bind_runWith_presampled_eq_online
    {α γ σ R : Type} (consume : List Bool → Bool) (dflt : R)
    (step : List Bool → σ → R → List Bool × σ) (μ : PMF R)
    (prog : OracleComp (unifSpec ⊕ₒ fun _ : Unit × List Bool => List Bool) α)
    (N : ℕ) (hbound : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog N) :
    ∀ (M : ℕ) (_hNM : N ≤ M) (st : σ) (cont : α × σ → PMF γ),
      ((PMF.iid μ M).bind fun rs =>
        (ProbOracleComp.runWith (fun req s =>
          if consume req.2 then
            let p := step req.2 s.1 (s.2.headD dflt)
            PMF.pure (p.1, (p.2, s.2.tail))
          else PMF.pure ([], s)) prog (st, List.ofFn rs)).bind fun res =>
            cont (res.1, res.2.1)) =
      (ProbOracleComp.runWith (fun req s =>
        if consume req.2 then
          μ.bind fun r =>
            let p := step req.2 s r
            PMF.pure (p.1, p.2)
        else PMF.pure ([], s)) prog st).bind cont := by
  induction hbound with
  | pure a n =>
    intro M _ st cont
    simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.run_interpret_pure,
      Probability.PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.bind_const]
  | liftBind q pcont n hcont ih =>
    intro M hNM st cont
    cases q with
    | inl j =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind]
      dsimp only [StateT.run, StateT.lift]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, pmf_norm]
      pmf_swap with r
      simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
        ih r M (by simpa using hNM) st cont
    | inr req =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind]
      dsimp only [StateT.run]
      by_cases hcons : consume req.2
      · simp only [hcons, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.pure_bind]
        have h1M : 1 ≤ M := by simp only [Sum.elim_inr] at hNM; omega
        obtain ⟨M', hMeq⟩ := Nat.exists_eq_add_of_le' h1M
        subst hMeq
        have hnM' : n ≤ M' := by simp only [Sum.elim_inr] at hNM; omega
        simp only [PMF.iid, PMF.monad_bind_eq_bind, pmf_norm, List.ofFn_succ, Fin.cons_zero,
          Fin.cons_succ, List.headD_cons, List.tail_cons]
        refine congrArg (PMF.bind μ) (funext fun r => ?_)
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
          ih (step req.2 st r).1 M' hnM' (step req.2 st r).2 cont
      · simp only [hcons, Bool.false_eq_true, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.pure_bind]
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
          ih [] M (by simp only [Sum.elim_inr] at hNM; omega) st cont

private theorem runWith_log_drop_map
    {α : Type} (consume : List Bool → Bool) (step : List Bool → PMF (List Bool))
    (prog : OracleComp (unifSpec ⊕ₒ fun _ : Unit × List Bool => List Bool) α) :
    ∀ st : List (List Bool),
      (ProbOracleComp.runWith (fun req q =>
        if consume req.2 then (step req.2).map (fun ans => (ans, req.2 :: q))
        else PMF.pure ([], q)) prog st).map Prod.fst =
      (ProbOracleComp.runWith (fun req (_ : Unit) =>
        if consume req.2 then (step req.2).map (fun ans => (ans, ()))
        else PMF.pure ([], ())) prog ()).map Prod.fst := by
  induction prog using OracleComp.induction with
  | pure a =>
    intro st
    simp [ProbOracleComp.runWith_eq_run_interpret]
  | query_bind q cont ih =>
    intro st
    cases q with
    | inl j =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, PFunctor.FreeM.bind_eq_bind,
        OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind]
      dsimp only [StateT.run, StateT.lift]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih r st
    | inr req =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, PFunctor.FreeM.bind_eq_bind,
        OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind]
      dsimp only [StateT.run]
      by_cases hcons : consume req.2
      · simp only [hcons, ↓reduceIte, PMF.monad_bind_eq_bind, ← PMF.bind_pure_comp,
          Function.comp_def, PMF.bind_bind, PMF.pure_bind]
        refine congrArg (PMF.bind _) (funext fun ans => ?_)
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run,
          ← PMF.bind_pure_comp, Function.comp_def] using ih ans (req.2 :: st)
      · simp only [hcons, Bool.false_eq_true, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.pure_bind]
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih [] st

private theorem runWith_realOnline_len {α : Type} (n : ℕ)
    (ansLaw : List Bool → PMF (List Bool))
    (prog : OracleComp (unifSpec ⊕ₒ fun _ : Unit × List Bool => List Bool) α) :
    ∀ (q : List (List Bool)) {r : α} {q' : List (List Bool)},
      (r, q') ∈ (ProbOracleComp.runWith (fun req q =>
        if req.2.length == n then (ansLaw req.2).map (fun ans => (ans, req.2 :: q))
        else PMF.pure ([], q)) prog q).support →
      (∀ M ∈ q, M.length = n) → ∀ M ∈ q', M.length = n := by
  let oracle : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
    if req.2.length == n then (ansLaw req.2).map (fun ans => (ans, req.2 :: q))
    else PMF.pure ([], q)
  change ∀ q {r q'}, (r, q') ∈ (ProbOracleComp.runWith oracle prog q).support →
    (∀ M ∈ q, M.length = n) → ∀ M ∈ q', M.length = n
  induction prog using OracleComp.induction with
  | pure a =>
    intro q r q' hr hq
    simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.run_interpret_pure,
      Probability.PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
    rcases hr with ⟨_, rfl⟩
    exact hq
  | query_bind x cont ih =>
    intro q r q' hr hq
    rw [ProbOracleComp.runWith_eq_run_interpret, PFunctor.FreeM.bind_eq_bind,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨⟨ans, q1⟩, h1, h2⟩ := hr
    apply ih ans q1 (by simpa [ProbOracleComp.runWith_eq_run_interpret] using h2)
    cases x with
    | inl j =>
      supp_cases h1 [OracleComp.sumHandler, StateT.run, StateT.lift]
      exact hq
    | inr req =>
      simp only [OracleComp.sumHandler, StateT.run, oracle] at h1
      split_ifs at h1 with hlenReq
      · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at h1
        rcases h1 with ⟨_, _, _, rfl⟩
        intro M hM
        rcases List.mem_cons.mp hM with rfl | hM'
        · exact beq_iff_eq.mp hlenReq
        · exact hq M hM'
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
        rcases h1 with ⟨_, rfl⟩
        exact hq

private theorem runWith_realOnline_props {α : Type} (n : ℕ)
    (ansLaw : List Bool → PMF (List Bool))
    (prog : OracleComp (unifSpec ⊕ₒ fun _ : Unit × List Bool => List Bool) α)
    {N : ℕ} (hbound : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog N)
    {res : α} {queried : List (List Bool)}
    (hmem : (res, queried) ∈ (ProbOracleComp.runWith (fun req q =>
      if req.2.length == n then (ansLaw req.2).map (fun ans => (ans, req.2 :: q))
      else PMF.pure ([], q)) prog []).support) :
    (∀ M ∈ queried, M.length = n) ∧ queried.length ≤ N := by
  have hlen : ∀ M ∈ queried, M.length = n :=
    runWith_realOnline_len n ansLaw prog [] hmem fun _ h => False.elim (List.not_mem_nil h)
  have hcount : queried.length ≤ N := by
    rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
    refine (OracleComp.IsCostBounded.measure_le hbound _ List.length
      (fun x q ans q' hx => ?_) hmem).trans_eq (by simp)
    cases x with
    | inl j =>
      supp_cases hx [OracleComp.sumHandler, StateT.lift]
      simp
    | inr req =>
      simp only [OracleComp.sumHandler] at hx
      split_ifs at hx
      · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨_, _, _, rfl⟩
        simp
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨_, rfl⟩
        simp
  exact ⟨hlen, hcount⟩

private theorem runWith_mem_support_subset {α : Type}
    (oracle : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool))
    (hstep : ∀ req q ans q', (ans, q') ∈ (oracle req q).support → q ⊆ q')
    (prog : OracleComp (unifSpec ⊕ₒ fun _ : Unit × List Bool => List Bool) α) :
    ∀ (q : List (List Bool)) {res : α} {q' : List (List Bool)},
      (res, q') ∈ (ProbOracleComp.runWith oracle prog q).support → q ⊆ q' := by
  induction prog using OracleComp.induction with
  | pure a =>
    intro q res q' h
    simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.run_interpret_pure,
      Probability.PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact fun _ hm => hm
  | query_bind x cont ih =>
    intro q res q' h
    rw [ProbOracleComp.runWith_eq_run_interpret, PFunctor.FreeM.bind_eq_bind,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨ans, q1⟩, h1, h2⟩ := h
    have h12 : q1 ⊆ q' := ih ans q1 (by simpa [ProbOracleComp.runWith_eq_run_interpret] using h2)
    cases x with
    | inl j =>
      supp_cases h1 [OracleComp.sumHandler, StateT.run, StateT.lift]
      exact h12
    | inr req =>
      simp only [OracleComp.sumHandler] at h1
      dsimp only [StateT.run] at h1
      exact fun z hz => h12 (hstep req q ans q1 h1 hz)

private theorem runWith_oracle_zero_of_bad {α : Type}
    (o : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool))
    (hsub : ∀ req q ans q1, (ans, q1) ∈ (o req q).support → q ⊆ q1)
    (cont : List Bool → OracleComp (unifSpec ⊕ₒ fun _ : Unit × List Bool => List Bool) α)
    (req : Unit × List Bool) (st : List (List Bool)) (res : α) (q' : List (List Bool))
    (hq1 : ∀ ans q1, (ans, q1) ∈ (o req st).support → q1 = req.2 :: st)
    (hbad : req.2 ∉ q') (p : List Bool × List (List Bool)) :
    o req st p * (ProbOracleComp.runWith o (cont p.1) p.2) (res, q') = 0 := by
  by_cases hm1 : p ∈ (o req st).support
  · have hp2 : p.2 = req.2 :: st := hq1 p.1 p.2 hm1
    by_cases hm2 : (res, q') ∈ (ProbOracleComp.runWith o (cont p.1) p.2).support
    · rw [hp2] at hm2
      exact False.elim (hbad (runWith_mem_support_subset o hsub (cont p.1) (req.2 :: st) hm2
        List.mem_cons_self))
    · simp [by simpa [PMF.mem_support_iff] using hm2]
  · simp [by simpa [PMF.mem_support_iff] using hm1]

private theorem runWith_oracle_subset_cons (n : ℕ) (law : List Bool → PMF (List Bool))
    (req : Unit × List Bool) (q : List (List Bool)) (ans : List Bool) (q1 : List (List Bool))
    (h : (ans, q1) ∈ (if req.2.length == n then (law req.2).map fun a => (a, req.2 :: q)
      else PMF.pure ([], q)).support) : q ⊆ q1 := by
  split_ifs at h
  · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, hq⟩
    exact hq ▸ List.subset_cons_self _ _
  · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact fun _ hm => hm

private theorem runWith_oracleSim_apply_eq_real_step {α : Type} (n : ℕ)
    (goodMsg : List Bool → Bool) (p : ℕ) [NeZero p]
    (realSig simSig : List Bool → ZMod p → List Bool) (shift : List Bool → ZMod p)
    (hsig : ∀ msg r, msg.length = n → goodMsg msg = true →
      simSig msg (r + shift msg) = realSig msg r)
    (cont : List Bool → OracleComp (unifSpec ⊕ₒ fun _ : Unit × List Bool => List Bool) α)
    (oSim oReal : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool))
    (hoSim : oSim = fun req q => if req.2.length == n then if goodMsg req.2 then
      (PMF.uniformOfFintype (ZMod p)).map fun ρ => (simSig req.2 ρ, req.2 :: q)
      else PMF.pure ([], req.2 :: q) else PMF.pure ([], q))
    (hoReal : oReal = fun req q => if req.2.length == n then
      (PMF.uniformOfFintype (ZMod p)).map fun r => (realSig req.2 r, req.2 :: q)
      else PMF.pure ([], q))
    (hsubSim : ∀ req q ans q1, (ans, q1) ∈ (oSim req q).support → q ⊆ q1)
    (hsubReal : ∀ req q ans q1, (ans, q1) ∈ (oReal req q).support → q ⊆ q1)
    (ih : ∀ r s res q', (∀ M ∈ q', goodMsg M = true) →
      (ProbOracleComp.runWith oSim (cont r) s) (res, q') =
      (ProbOracleComp.runWith oReal (cont r) s) (res, q'))
    (req : Unit × List Bool) (st : List (List Bool)) (res : α) (q' : List (List Bool))
    (hgood : ∀ M ∈ q', goodMsg M = true) :
    ((oSim req st).bind fun p => (ProbOracleComp.runWith oSim (cont p.1) p.2)) (res, q') =
    ((oReal req st).bind fun p => (ProbOracleComp.runWith oReal (cont p.1) p.2)) (res, q') := by
  rw [PMF.bind_apply, PMF.bind_apply]
  by_cases hlen : req.2.length == n
  · by_cases hgm : goodMsg req.2 = true
    · have ho : oSim req st = oReal req st := by
        rw [hoSim, hoReal]; dsimp only
        simp only [hlen, hgm, ↓reduceIte, ← PMF.bind_pure_comp]
        refine (PMF.uniformOfFintype_bind_equiv (Equiv.addRight (shift req.2))
          fun ρ => PMF.pure (simSig req.2 ρ, req.2 :: st)).symm.trans ?_
        exact congrArg (PMF.bind _) (funext fun r => by
          simp [hsig req.2 r (beq_iff_eq.mp hlen) hgm])
      rw [ho]
      exact tsum_congr fun ⟨ans, q1⟩ => congrArg (_ * ·) (ih ans q1 res q' hgood)
    · have hbad : req.2 ∉ q' := fun hm => hgm (hgood req.2 hm)
      have hgmF : goodMsg req.2 = false := Bool.eq_false_iff.mpr hgm
      refine tsum_congr fun pt => ?_
      refine (runWith_oracle_zero_of_bad oSim hsubSim cont req st res q' (fun ans q1 h => by
        rw [hoSim] at h; simp only [hlen, hgmF, Bool.false_eq_true, ↓reduceIte,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at h; exact h.2) hbad pt).trans ?_
      exact (runWith_oracle_zero_of_bad oReal hsubReal cont req st res q' (fun ans q1 h => by
        rw [hoReal] at h; simp only [hlen, ↓reduceIte, PMF.mem_support_map_iff,
          Prod.mk.injEq] at h; rcases h with ⟨_, _, _, hq⟩; exact hq.symm) hbad pt).symm
  · have ho : oSim req st = oReal req st := by rw [hoSim, hoReal]; simp [hlen]
    rw [ho]
    exact tsum_congr fun pt => congrArg (_ * ·) (ih pt.1 pt.2 res q' hgood)

private theorem runWith_oracleSim_apply_eq_real {α : Type} (n : ℕ)
    (goodMsg : List Bool → Bool) (p : ℕ) [NeZero p]
    (realSig simSig : List Bool → ZMod p → List Bool) (shift : List Bool → ZMod p)
    (hsig : ∀ msg r, msg.length = n → goodMsg msg = true →
      simSig msg (r + shift msg) = realSig msg r)
    (prog : OracleComp (unifSpec ⊕ₒ fun _ : Unit × List Bool => List Bool) α) :
    ∀ (st : List (List Bool)) (res : α) (q' : List (List Bool)),
      (∀ M ∈ q', goodMsg M = true) →
      (ProbOracleComp.runWith (fun req q => if req.2.length == n then if goodMsg req.2 then
        (PMF.uniformOfFintype (ZMod p)).map fun ρ => (simSig req.2 ρ, req.2 :: q)
        else PMF.pure ([], req.2 :: q) else PMF.pure ([], q)) prog st) (res, q') =
      (ProbOracleComp.runWith (fun req q => if req.2.length == n then
        (PMF.uniformOfFintype (ZMod p)).map fun r => (realSig req.2 r, req.2 :: q)
        else PMF.pure ([], q)) prog st) (res, q') := by
  let oSim : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
    if req.2.length == n then if goodMsg req.2 then
      (PMF.uniformOfFintype (ZMod p)).map fun ρ => (simSig req.2 ρ, req.2 :: q)
    else PMF.pure ([], req.2 :: q) else PMF.pure ([], q)
  let oReal : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
    if req.2.length == n then
      (PMF.uniformOfFintype (ZMod p)).map fun r => (realSig req.2 r, req.2 :: q)
    else PMF.pure ([], q)
  have hsubSim : ∀ req q ans q1, (ans, q1) ∈ (oSim req q).support → q ⊆ q1 := by
    have hEq : ∀ req q, oSim req q = if req.2.length == n then ((if goodMsg req.2 then
        (PMF.uniformOfFintype (ZMod p)).map (simSig req.2) else PMF.pure []).map
          fun a => (a, req.2 :: q)) else PMF.pure ([], q) := by
      intro req q; dsimp only [oSim]; split_ifs <;> simp [PMF.map_comp, Function.comp_def]
    intro req q ans q1 h; rw [hEq] at h
    exact runWith_oracle_subset_cons n (fun m => if goodMsg m then
      (PMF.uniformOfFintype (ZMod p)).map (simSig m) else PMF.pure []) req q ans q1 h
  have hsubReal : ∀ req q ans q1, (ans, q1) ∈ (oReal req q).support → q ⊆ q1 := by
    have hEqR : ∀ req q, oReal req q = if req.2.length == n then
        (((PMF.uniformOfFintype (ZMod p)).map (realSig req.2)).map
          fun a => (a, req.2 :: q)) else PMF.pure ([], q) := by
      intro req q; dsimp only [oReal]; split_ifs <;> simp [PMF.map_comp, Function.comp_def]
    intro req q ans q1 h; rw [hEqR] at h
    exact runWith_oracle_subset_cons n
      (fun m => (PMF.uniformOfFintype (ZMod p)).map (realSig m)) req q ans q1 h
  change ∀ st res q', (∀ M ∈ q', goodMsg M = true) →
    (ProbOracleComp.runWith oSim prog st) (res, q') =
    (ProbOracleComp.runWith oReal prog st) (res, q')
  induction prog using OracleComp.induction with
  | pure a => intro st res q' _; simp [ProbOracleComp.runWith_eq_run_interpret]
  | query_bind x cont ih =>
    intro st res q' hgood
    rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret,
      PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_bind,
      OracleComp.interpret_query, OracleComp.interpret_query, StateT.run_bind, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_bind_eq_bind]
    cases x with
    | inl j =>
      simp only [OracleComp.sumHandler, StateT.run, StateT.lift, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
      refine tsum_congr fun r => congrArg (_ * ·) ?_
      simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih r st res q' hgood
    | inr req =>
      simp only [OracleComp.sumHandler, StateT.run]
      simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
        runWith_oracleSim_apply_eq_real_step n goodMsg p realSig simSig shift hsig cont
          oSim oReal rfl rfl hsubSim hsubReal (fun r s res' q'' hg => by
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
              ih r s res' q'' hg) req st res q' hgood

/-! ### Main EUF-CMA reduction and theorems -/

private theorem runWith_map {α β σ : Type} (f : α → β)
    (oracle : Unit × List Bool → StateT σ PMF (List Bool))
    (prog : FunctionOracleComp Unit α) (s : σ) :
    ProbOracleComp.runWith oracle (f <$> prog) s =
      (ProbOracleComp.runWith oracle prog s).map (fun p => (f p.1, p.2)) := by
  induction prog using OracleComp.induction generalizing s with
  | pure a => simp [ProbOracleComp.runWith_eq_run_interpret]
  | query_bind q cont ih =>
    have hmap : f <$> (PFunctor.FreeM.bind (OracleComp.query q) cont) =
        OracleComp.query q >>= fun r => f <$> cont r := by
      rw [PFunctor.FreeM.bind_eq_bind, ← bind_pure_comp, bind_assoc]
      congr 1 with r
      exact bind_pure_comp f (cont r)
    rw [hmap]
    simp only [ProbOracleComp.runWith_eq_run_interpret, PFunctor.FreeM.bind_eq_bind,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    simpa only [ProbOracleComp.runWith_eq_run_interpret] using ih p.1 p.2

private def watersRealSigWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (α β : ZMod (P.G₀.order d)) (u' : P.G₀.Carrier d) (us : List (P.G₀.Carrier d))
    (msg : List Bool) (r : ZMod (P.G₀.order d)) : List Bool :=
  let g := P.G₀.generator d
  encWatersSig ⟨P.G₀.encode d ((α * β) • g + r • watersHashElem P d u' us msg),
    P.G₀.encode d (r • g)⟩

private theorem eval_watersSign_eq_realSig (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n a b α' : ℕ) (αs : List ℕ) (msg : List Bool) :
    let d := description n
    let g := P.G₀.generator d
    let sk := (watersKeyPairOfExps P n d a b α' αs).2
    ProbComp.eval (watersSign P description sk msg) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun r =>
        PMF.pure (watersRealSigWord P d (a : ZMod (P.G₀.order d)) (b : ZMod (P.G₀.order d))
          ((α' : ZMod (P.G₀.order d)) • g)
          (αs.map fun αi : ℕ => (αi : ZMod (P.G₀.order d)) • g) msg (r : ZMod (P.G₀.order d))) := by
  intro d g sk
  dsimp only [sk, watersSign, watersKeyPairOfExps]
  rw [watersSKDecoder.decode_enc]
  simp only [beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  dsimp only [watersSignWithNonce, watersRealSigWord, d, g]
  have hus : (αs.map fun αi => P.G₀.smul (description n, αi,
      P.G₀.encode (description n) (P.G₀.generator (description n)))) =
      (αs.map fun αi : ℕ => (αi : ZMod (P.G₀.order (description n))) •
        P.G₀.generator (description n)).map (P.G₀.encode (description n)) := by
    rw [List.map_map]
    refine List.map_congr_left fun αi _ => ?_
    dsimp only [Function.comp_def]
    exact P.G₀.smul_encode _ _ _
  rw [P.G₀.smul_encode, P.G₀.smul_encode, hus, watersHashWord_encode_eq,
    watersSanitizeElem_encode, P.G₀.smul_encode, P.G₀.add_encode, P.G₀.smul_encode]
  simp only [Nat.cast_mul]

private theorem watersSimPKWord_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (α β y' : ZMod (P.G₀.order d)) (ys : List (ZMod (P.G₀.order d)))
    (k m x' : ℕ) (xs : List ℕ) :
    let g := P.G₀.generator d
    let p := P.G₀.order d
    let u' := (y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g
    let us := (ys.zip xs).map fun q => (q.1 + β * (q.2 : ZMod p)) • g
    watersSimPKWord P d n (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g))
      k m x' y'.val xs (ys.map ZMod.val) =
      encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
        P.G₀.encode d u', us.map (P.G₀.encode d)⟩ := by
  intro g p u' us
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  have hkm : (((x' % p + (p - (k * m) % p)) % p : ℕ) : ZMod p) =
      (x' : ZMod p) - (k : ZMod p) * m := by
    have hle : (k * m) % p ≤ p := (Nat.mod_lt _ (P.G₀.prime_order d).pos).le
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod,
      ZMod.natCast_mod]
    push_cast; ring
  have hu' : P.G₀.add (d, P.G₀.smul (d, y'.val, P.G₀.encode d g),
      P.G₀.smul (d, (x' % p + (p - (k * m) % p)) % p,
        watersSanitizeElem P d (P.G₀.encode d (β • g)))) = P.G₀.encode d u' := by
    rw [watersSanitizeElem_encode, P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.add_encode,
      ZMod.natCast_zmod_val, smul_smul, hkm, ← add_smul, mul_comm _ β]
  have hus : ((ys.map ZMod.val).zip xs).map (fun pPair =>
      P.G₀.add (d, P.G₀.smul (d, pPair.1, P.G₀.encode d g),
        P.G₀.smul (d, pPair.2, watersSanitizeElem P d (P.G₀.encode d (β • g))))) =
      us.map (P.G₀.encode d) := by
    dsimp only [us]
    rw [List.zip_map_left, List.map_map, List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_def, Prod.map, id_eq, watersSanitizeElem_encode, P.G₀.smul_encode,
      P.G₀.add_encode, ZMod.natCast_zmod_val, smul_smul]
    rw [← add_smul, mul_comm _ β]
  dsimp only [watersSimPKWord, g]
  rw [hu', hus, watersSanitizeElem_encode, watersSanitizeElem_encode]

private theorem watersSimReplyWord_eq_realSig (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (n K m k x' : ℕ) (xs : List ℕ)
    (hOrd : K * m < P.G₀.order d) (hm : 0 < m) (hk : k < K) (hnK : n < K)
    (hx' : x' < m) (hlenxs : xs.length = n) (hxs : ∀ x ∈ xs, x < m)
    (α β y' : ZMod (P.G₀.order d)) (ys : List (ZMod (P.G₀.order d))) (hlenys : ys.length = n)
    (caller : WatersSimCaller P.toPairingGroupFamily) (hgrp : caller.groupParameters = d)
    (hleft : caller.leftWord = P.G₀.encode d (α • P.G₀.generator d))
    (hu' : caller.uPrimeWord = P.G₀.encode d ((y' + β * ((x' : ZMod (P.G₀.order d)) -
      (k : ZMod (P.G₀.order d)) * m)) • P.G₀.generator d))
    (hus : caller.uWords = ((ys.zip xs).map fun q =>
      (q.1 + β * (q.2 : ZMod (P.G₀.order d))) • P.G₀.generator d).map (P.G₀.encode d))
    (hpar : caller.params = ⟨k, m, x', xs, y'.val, ys.map ZMod.val⟩)
    (msg : List Bool) (hf : watersF m k x' xs msg ≠ 0) (ρ : ZMod (P.G₀.order d)) :
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let u' := (y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g
    let us := (ys.zip xs).map fun q => (q.1 + β * (q.2 : ZMod p)) • g
    let shift := α * (watersF m k x' xs msg : ZMod p)⁻¹
    watersSimReplyWord P caller msg (ρ + shift).val =
      watersRealSigWord P d α β u' us msg ρ := by
  intro p g u' us shift
  have hpPos : 0 < p := (P.G₀.prime_order d).pos
  have : NeZero p := ⟨hpPos.ne'⟩
  let fMod := watersFMod m k x' xs p msg
  have hfMod : fMod ≠ 0 :=
    mt (watersFMod_eq_zero_iff hOrd.le hm hk hnK hx' xs hlenxs hxs msg).mp hf
  have hflt : fMod < p := Nat.mod_lt _ hpPos
  have hcop : Nat.Coprime fMod p := ((P.G₀.prime_order d).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hfMod) hflt)).symm
  have hfCast : (fMod : ZMod p) = (watersF m k x' xs msg : ZMod p) :=
    watersFMod_cast_eq hpPos hm hx' xs hxs msg
  have hfZ : (watersF m k x' xs msg : ZMod p) ≠ 0 := by
    rw [← hfCast]; intro hz
    exact hfMod (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff fMod p).mp hz) hflt)
  have hfInv : (BinaryGcd.modInv fMod p : ZMod p) = (watersF m k x' xs msg : ZMod p)⁻¹ := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val hpPos hcop, ZMod.natCast_zmod_val, hfCast]
  have hj : (watersJMod y'.val (ys.map ZMod.val) p msg : ZMod p) = watersJ y' ys msg := by
    rw [watersJMod_cast_eq, ZMod.natCast_zmod_val, List.map_map]
    simp [Function.comp_def]
  have hhash : watersHashWord P d caller.uPrimeWord caller.uWords msg = P.G₀.encode d
      ((watersJ y' ys msg + β * (watersF m k x' xs msg : ZMod p)) • g) := by
    rw [hu', hus, watersHashWord_encode_eq]
    exact congrArg (P.G₀.encode d)
      (watersHashElem_watersSim_eq P d k m x' β y' ys xs msg (hlenys.trans hlenxs.symm))
  have hhash' : watersHashElem P d u' us msg =
      (watersJ y' ys msg + β * (watersF m k x' xs msg : ZMod p)) • g :=
    watersHashElem_watersSim_eq P d k m x' β y' ys xs msg (hlenys.trans hlenxs.symm)
  dsimp only [watersSimReplyWord, watersRealSigWord]
  rw [hgrp, hpar, hleft, show (fMod == 0) = false from beq_false_of_ne hfMod]
  simp only [Bool.false_eq_true, ↓reduceIte, watersSanitizeElem_encode, P.G₀.smul_encode,
    P.G₀.add_encode, hhash, hhash']
  congr 2
  · rw [smul_smul, smul_smul, ← add_smul]
    conv_rhs => rw [smul_smul, ← add_smul]
    refine congrArg (P.G₀.encode d) (congrArg (fun s : ZMod p => s • P.G₀.generator d) ?_)
    rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hpPos).le, ZMod.natCast_self,
      ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_zmod_val, Nat.cast_mul, hfInv, hj]
    dsimp only [shift]
    field_simp [hfZ]; ring
  · rw [smul_smul, ← add_smul]
    refine congrArg (P.G₀.encode d) (congrArg (fun s : ZMod p => s • P.G₀.generator d) ?_)
    rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hpPos).le, ZMod.natCast_self,
      ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_zmod_val, hfInv]
    dsimp only [shift]
    ring

private theorem watersCDHWordFinish_eq_cdh (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc) (n k m x' : ℕ) (xs : List ℕ)
    (hlenxs : xs.length = n) (α β y' : ZMod (P.G₀.order (description n)))
    (ys : List (ZMod (P.G₀.order (description n)))) (hlenys : ys.length = n)
    (msg sigWord outWord : List Bool) (hpair : (Decoder.bits.pair Decoder.bits).decode outWord =
      (msg, sigWord)) (hf : watersF m k x' xs msg = 0)
    (hver : watersVerify P description
      (encWatersPK ⟨n, P.G₀.encode (description n) (α • P.G₀.generator (description n)),
        P.G₀.encode (description n) (β • P.G₀.generator (description n)),
        P.G₀.encode (description n) ((y' + β * ((x' : ZMod (P.G₀.order (description n))) -
          (k : ZMod (P.G₀.order (description n))) * m)) • P.G₀.generator (description n)),
        ((ys.zip xs).map fun q => (q.1 + β * (q.2 : ZMod (P.G₀.order (description n)))) •
          P.G₀.generator (description n)).map (P.G₀.encode (description n))⟩)
      msg sigWord = true) :
    watersCDHWordFinish P (description n) ⟨k, m, x', xs, y'.val, ys.map ZMod.val⟩ outWord =
      P.G₀.encode (description n) ((α * β) • P.G₀.generator (description n)) := by
  let d := description n
  let p := P.G₀.order d
  let g := P.G₀.generator d
  have hpPos : 0 < p := (P.G₀.prime_order d).pos
  have : NeZero p := ⟨hpPos.ne'⟩
  have hhash : watersHashElem P d
      ((y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g)
      ((ys.zip xs).map fun q => (q.1 + β * (q.2 : ZMod p)) • g) msg =
      watersJ y' ys msg • g := by
    dsimp only [g]
    rw [watersHashElem_watersSim_eq P d k m x' β y' ys xs msg (hlenys.trans hlenxs.symm), hf]
    simp
  obtain ⟨σ₁, σ₂, hsigDec, hextract⟩ :=
    cdhExtract_of_watersVerify P hSym description n α β (watersJ y' ys msg) _ _ msg sigWord
      hhash hver
  have hj : (watersJMod y'.val (ys.map ZMod.val) p msg : ZMod p) = watersJ y' ys msg := by
    rw [watersJMod_cast_eq, ZMod.natCast_zmod_val, List.map_map]
    simp [Function.comp_def]
  dsimp only [watersCDHWordFinish]
  rw [hpair, hsigDec, watersSanitizeElem_encode, watersSanitizeElem_encode, P.G₀.smul_encode,
    P.G₀.add_encode, ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hpPos).le, ZMod.natCast_self,
    ZMod.natCast_mod, zero_sub, hj, neg_smul, ← sub_eq_add_neg, hextract]

private theorem watersJMod_mod_eq {p : ℕ} (hp : 0 < p) (y' : ℕ) (ys : List ℕ) (msg : List Bool) :
    watersJMod (y' % p) (ys.map (· % p)) p msg = watersJMod y' ys p msg := by
  have : NeZero p := ⟨hp.ne'⟩
  have hlt (a : ℕ) (ys' : List ℕ) : watersJMod a ys' p msg < p := by
    have gen : ∀ (m : List Bool) (y : List ℕ) (acc : ℕ), acc < p →
        ((m.zip y).foldl (fun a t => if t.1 then (a + t.2) % p else a) acc) < p := by
      intro m
      induction m with
      | nil => intro y acc h; simpa using h
      | cons b m ih =>
        intro y acc h
        cases y with
        | nil => simpa using h
        | cons v y =>
          simp only [List.zip_cons_cons, List.foldl_cons]
          cases b
          · exact ih y acc h
          · exact ih y ((acc + v) % p) (Nat.mod_lt _ hp)
    exact gen msg ys' (a % p) (Nat.mod_lt _ hp)
  have hZ : (watersJMod (y' % p) (ys.map (· % p)) p msg : ZMod p) =
      (watersJMod y' ys p msg : ZMod p) := by
    rw [watersJMod_cast_eq, watersJMod_cast_eq, List.map_map]
    simp [Function.comp_def, ZMod.natCast_mod]
  simpa only [ZMod.val_natCast_of_lt (hlt _ _), ZMod.val_natCast_of_lt (hlt y' ys)] using
    congrArg ZMod.val hZ

private noncomputable def watersCDHWordTail (P : DecodablePairingGroupFamily)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins : ℕ) (n : ℕ) (d : P.G₀.Desc) (uWord vWord : List Bool)
    (_Q k m x' : ℕ) (xs : List ℕ) (y' : ℕ) (ys bank : List ℕ) : ProbComp (List Bool) :=
  let params : WatersSimParams := ⟨k, m, x', xs, y', ys⟩
  let pkWord := watersSimPKWord P d n uWord vWord k m x' y' xs ys
  let coinsLen := cCoins * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ degCoins
  do
    let forgerCoins ← BitString.sampleList coinsLen
    let caller : WatersSimCaller P.toPairingGroupFamily :=
      ⟨n, d, uWord, pkWord,
        (watersPKDecoder.decode pkWord).uPrimeWord,
        (watersPKDecoder.decode pkWord).uWords,
        forgerCoins, params, bank⟩
    let simRes ← (ProbOracleComp.runState
      (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        forgerCoins (encProd encUnary encBits (n, pkWord)))
      (fun req st => pure (watersSimWordStep P caller req st))).run bank
    return watersCDHWordFinish P d params simRes.1

private theorem watersSimReplyWord_congr_mod (P : DecodablePairingGroupFamily)
    (c1 c2 : WatersSimCaller P.toPairingGroupFamily)
    (hgrp : c1.groupParameters = c2.groupParameters) (hleft : c1.leftWord = c2.leftWord)
    (hu' : c1.uPrimeWord = c2.uPrimeWord) (hus : c1.uWords = c2.uWords)
    (hk : c1.params.k = c2.params.k) (hm : c1.params.modM = c2.params.modM)
    (hx' : c1.params.xPrime = c2.params.xPrime) (hxs : c1.params.xs = c2.params.xs)
    (hj : ∀ msg, watersJMod c1.params.yPrime c1.params.ys (P.G₀.order c1.groupParameters) msg =
      watersJMod c2.params.yPrime c2.params.ys (P.G₀.order c2.groupParameters) msg)
    (msg : List Bool) (r : ℕ) :
    watersSimReplyWord P c1 msg r = watersSimReplyWord P c2 msg r := by
  have hj' : watersJMod c1.params.yPrime c1.params.ys (P.G₀.order c2.groupParameters) msg =
      watersJMod c2.params.yPrime c2.params.ys (P.G₀.order c2.groupParameters) msg :=
    hgrp ▸ hj msg
  dsimp only [watersSimReplyWord]
  rw [hgrp, hleft, hu', hus, hk, hm, hx', hxs, hj']

private theorem runWith_simWordStep_mod_eq {α : Type} (P : DecodablePairingGroupFamily)
    (c1 c2 : WatersSimCaller P.toPairingGroupFamily)
    (hgrp : c1.groupParameters = c2.groupParameters) (hsec : c1.secParam = c2.secParam)
    (hrep : ∀ msg r, watersSimReplyWord P c1 msg r = watersSimReplyWord P c2 msg r)
    (prog : FunctionOracleComp Unit α) :
    ∀ bank : List ℕ,
      (ProbOracleComp.runWith (fun req st => PMF.pure (watersSimWordStep P c1 req st))
        prog bank).map Prod.fst =
      (ProbOracleComp.runWith (fun req st => PMF.pure (watersSimWordStep P c2 req st))
        prog (bank.map (· % P.G₀.order c1.groupParameters))).map Prod.fst := by
  let p := P.G₀.order c1.groupParameters
  induction prog using OracleComp.induction with
  | pure a => intro bank; simp [ProbOracleComp.runWith_eq_run_interpret]
  | query_bind x cont ih =>
    intro bank
    simp only [ProbOracleComp.runWith_eq_run_interpret, PFunctor.FreeM.bind_eq_bind,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    cases x with
    | inl j =>
      simp only [OracleComp.sumHandler]
      dsimp only [StateT.run, StateT.lift]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind _) (funext fun r => by
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih r bank)
    | inr req =>
      simp only [OracleComp.sumHandler]
      dsimp only [StateT.run]
      simp only [PMF.pure_bind]
      have hhead : (bank.map (· % p)).headD 0 % P.G₀.order c2.groupParameters =
          bank.headD 0 % P.G₀.order c1.groupParameters := by
        cases bank with
        | nil => simp [← hgrp]
        | cons r rs => simp [← hgrp, p]
      have hs1 : watersSimWordStep P c1 req bank = if req.2.length == c2.secParam then
          (watersSimReplyWord P c2 req.2 (bank.headD 0 % P.G₀.order c1.groupParameters),
            bank.tail) else ([], bank) := by
        dsimp only [watersSimWordStep]; rw [hsec, hrep req.2]
      have hs2 : watersSimWordStep P c2 req (bank.map (· % p)) =
          if req.2.length == c2.secParam then
            (watersSimReplyWord P c2 req.2 (bank.headD 0 % P.G₀.order c1.groupParameters),
              bank.tail.map (· % p))
          else ([], bank.map (· % p)) := by
        dsimp only [watersSimWordStep]; rw [hhead, List.map_tail]
      rw [hs1, hs2]
      split_ifs
      · simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
          ih (watersSimReplyWord P c2 req.2 (bank.headD 0 % P.G₀.order c1.groupParameters))
            bank.tail
      · simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih [] bank

private theorem watersCDHWordTail_eval_cast_eq (P : DecodablePairingGroupFamily)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n : ℕ) (d : P.G₀.Desc) (uWord vWord : List Bool)
    (Q k m x' : ℕ) (xs : List ℕ) (y' : ℕ) (ys bank : List ℕ) :
    ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord Q k m x' xs
      ((y' : ZMod (P.G₀.order d)).val)
      (ys.map fun yi : ℕ => (yi : ZMod (P.G₀.order d)).val)
      (bank.map fun ri : ℕ => (ri : ZMod (P.G₀.order d)).val)) =
      ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord Q k m x' xs
        y' ys bank) := by
  let p := P.G₀.order d
  have hpPos : 0 < p := (P.G₀.prime_order d).pos
  have : NeZero p := ⟨hpPos.ne'⟩
  have hpk : watersSimPKWord P d n uWord vWord k m x' (y' : ZMod p).val xs
      (ys.map fun yi : ℕ => (yi : ZMod p).val) =
      watersSimPKWord P d n uWord vWord k m x' y' xs ys := by
    dsimp only [watersSimPKWord]
    have hy' : P.G₀.smul (d, (y' : ZMod p).val, P.G₀.encode d (P.G₀.generator d)) =
        P.G₀.smul (d, y', P.G₀.encode d (P.G₀.generator d)) := by
      rw [P.G₀.smul_encode, P.G₀.smul_encode, ZMod.natCast_zmod_val]
    have hys : ((ys.map fun yi : ℕ => (yi : ZMod p).val).zip xs).map (fun pPair =>
        P.G₀.add (d, P.G₀.smul (d, pPair.1, P.G₀.encode d (P.G₀.generator d)),
          P.G₀.smul (d, pPair.2, watersSanitizeElem P d vWord))) =
        (ys.zip xs).map (fun pPair =>
          P.G₀.add (d, P.G₀.smul (d, pPair.1, P.G₀.encode d (P.G₀.generator d)),
            P.G₀.smul (d, pPair.2, watersSanitizeElem P d vWord))) := by
      rw [List.zip_map_left, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      dsimp only [Function.comp_def, Prod.map, id_eq]
      rw [P.G₀.smul_encode, P.G₀.smul_encode, ZMod.natCast_zmod_val]
    rw [hy', hys]
  have hyMap : (ys.map fun yi : ℕ => (yi : ZMod p).val) = ys.map (· % p) :=
    List.map_congr_left fun yi _ => ZMod.val_natCast p yi
  have hjMod (msg : List Bool) :
      watersJMod (y' : ZMod p).val (ys.map fun yi : ℕ => (yi : ZMod p).val) p msg =
        watersJMod y' ys p msg := by
    simpa [hyMap, ZMod.val_natCast] using watersJMod_mod_eq hpPos y' ys msg
  dsimp only [watersCDHWordTail]
  rw [hpk]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState]
  simp only [ProbComp.eval_pure]
  have hbank : (bank.map fun ri : ℕ => (ri : ZMod p).val) = bank.map (· % p) :=
    List.map_congr_left fun ri _ => ZMod.val_natCast p ri
  let pkW := watersSimPKWord P d n uWord vWord k m x' y' xs ys
  let c1 : WatersSimCaller P.toPairingGroupFamily :=
    ⟨n, d, uWord, pkW, (watersPKDecoder.decode pkW).uPrimeWord,
      (watersPKDecoder.decode pkW).uWords, coins, ⟨k, m, x', xs, y', ys⟩, bank⟩
  let c2 : WatersSimCaller P.toPairingGroupFamily :=
    ⟨n, d, uWord, pkW, (watersPKDecoder.decode pkW).uPrimeWord,
      (watersPKDecoder.decode pkW).uWords, coins,
      ⟨k, m, x', xs, (y' : ZMod p).val, ys.map fun yi : ℕ => (yi : ZMod p).val⟩,
      bank.map fun ri : ℕ => (ri : ZMod p).val⟩
  have hfst := (runWith_simWordStep_mod_eq P c1 c2 rfl rfl (watersSimReplyWord_congr_mod P c1 c2
    rfl rfl rfl rfl rfl rfl rfl rfl fun msg => (hjMod msg).symm)
    (machine.runCoins (fun op word => (ProbOracleComp.query (op, word) :
      FunctionOracleComp Unit (List Bool))) coins (encProd encUnary encBits (n, pkW))) bank).symm
  rw [← hbank] at hfst
  have hbind : ∀ (μ : PMF (List Bool × List ℕ)) (f : List Bool → List Bool),
      (μ.bind fun s => PMF.pure (f s.1)) = (μ.map Prod.fst).bind fun w => PMF.pure (f w) :=
    fun μ f => by simp [← PMF.bind_pure_comp, PMF.bind_bind]
  rw [hbind _ (watersCDHWordFinish P d c2.params), hbind _ (watersCDHWordFinish P d c1.params),
    hfst]
  refine congrArg (PMF.bind _) (funext fun outWord => ?_)
  dsimp only [watersCDHWordFinish, c1, c2]
  rw [show watersJMod (y' : ZMod p).val (ys.map fun yi : ℕ => (yi : ZMod p).val)
    (P.G₀.order d) ((Decoder.bits.pair Decoder.bits).decode outWord).1 =
      watersJMod y' ys (P.G₀.order d) ((Decoder.bits.pair Decoder.bits).decode outWord).1 from
    hjMod _]

private def watersWinPred (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    (n : ℕ) (pkWord : List Bool) (out : (List Bool × List Bool) × List (List Bool)) : Bool :=
  (out.1.1.length == n) && !out.2.contains out.1.1 &&
    watersVerify P description pkWord out.1.1 out.1.2

private noncomputable def watersRealIdealRun (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n : ℕ) (α β γ : ZMod (P.G₀.order (description n)))
    (γs : Fin n → ZMod (P.G₀.order (description n))) :
    PMF ((List Bool × List Bool) × List (List Bool)) :=
  let d := description n
  let g := P.G₀.generator d
  let u' := γ • g
  let us := List.ofFn fun i => γs i • g
  let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
    P.G₀.encode d u', us.map (P.G₀.encode d)⟩
  let coinsLen := cCoins * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ degCoins
  (BitString.uniformList coinsLen).bind fun coins =>
    ProbOracleComp.runWith (fun req q =>
      if req.2.length == n then
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun r =>
          (watersRealSigWord P d α β u' us req.2 r, req.2 :: q)
      else PMF.pure ([], q))
      ((Decoder.bits.pair Decoder.bits).decode <$>
        machine.runCoins (fun op word => ProbOracleComp.query (op, word))
          coins (encProd encUnary encBits (n, pkWord))) []

private noncomputable def watersRealIdealGame (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n : ℕ) : Game :=
  let d := description n
  let p := P.G₀.order d
  let g := P.G₀.generator d
  (PMF.uniformOfFintype (ZMod p)).bind fun α =>
    (PMF.uniformOfFintype (ZMod p)).bind fun β =>
      (PMF.uniformOfFintype (ZMod p)).bind fun γ =>
        (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun γs =>
          let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
            P.G₀.encode d (γ • g), (List.ofFn fun i => γs i • g).map (P.G₀.encode d)⟩
          (watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind fun out =>
            PMF.pure (watersWinPred P description n pkWord out)

private noncomputable def watersSimNoLogGame (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ) : Game :=
  let d := description n
  let p := P.G₀.order d
  let g := P.G₀.generator d
  let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
  let K := Probability.dyadicSize n
  let m := Probability.dyadicSize (2 * Q)
  (PMF.uniformOfFintype (ZMod p)).bind fun α =>
    (PMF.uniformOfFintype (ZMod p)).bind fun β =>
      (PMF.uniformOfFintype (Fin K)).bind fun k =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
            (PMF.uniformOfFintype (ZMod p)).bind fun y' =>
              (PMF.iid (PMF.uniformOfFintype (ZMod p)) n).bind fun ys =>
                (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
                  (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d
                    (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g))
                    Q k.val m x'.val (List.ofFn fun i => (xs i).val)
                    y'.val (List.ofFn fun i => (ys i).val)
                    (List.ofFn fun i => (bank i).val))).map fun guess =>
                    decide (guess = P.G₀.encode d ((α * β) • g))

private theorem eufCmaRun_bank_left_eq (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (adversary : Forger)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n a b α' : ℕ) (αs : List ℕ)
    (hrunCoins : ∀ x (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary x.1 x.2) s =
        (BitString.uniformList (cCoins * ((encProd encUnary encBits x).length + 1) ^ degCoins)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits x)) s) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let pkSk := watersKeyPairOfExps P n d a b α' αs
    let u' := (α' : ZMod p) • g
    let us := αs.map fun αi : ℕ => (αi : ZMod p) • g
    (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbComp.unifFin k))
        ((SignatureScheme.signingOracleOn (·.length == n) (watersSign P description) pkSk.2)))
        (adversary n pkSk.1)).run [])).bind
        (fun out => PMF.pure (watersWinPred P description n pkSk.1 out)) =
      (BitString.uniformList (cCoins * ((encProd encUnary encBits
          (n, pkSk.1)).length + 1) ^ degCoins)).bind fun coins =>
        (ProbOracleComp.runWith (fun req q =>
          if req.2.length == n then
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun r =>
              PMF.pure (watersRealSigWord P d a b u' us req.2 r, req.2 :: q)
          else PMF.pure ([], q))
          ((Decoder.bits.pair Decoder.bits).decode <$>
            machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits (n, pkSk.1))) []).bind
          (fun out => PMF.pure (watersWinPred P description n pkSk.1 out)) := by
  intro d p g pkSk u' us
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let oExp : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
    if req.2.length == n then
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun r =>
        PMF.pure (watersRealSigWord P d a b u' us req.2 r, req.2 :: q)
    else PMF.pure ([], q)
  have hdec : (fun out => PMF.pure (watersWinPred P description n pkSk.1 out)) =
      (fun q : List Bool × List (List Bool) => PMF.pure (watersWinPred P description n pkSk.1
        ((Decoder.bits.pair Decoder.bits).decode q.1, q.2))) ∘
      fun r : (List Bool × List Bool) × List (List Bool) => (encProd encBits encBits r.1, r.2) := by
    funext r
    dsimp only [Function.comp_def]
    rw [(Decoder.bits.pair Decoder.bits).decode_enc]
  have hO : (fun q state => ProbComp.eval (SignatureScheme.signingOracleOn (·.length == n)
      (watersSign P description) pkSk.2 q state)) = oExp := by
    funext req q; dsimp only [SignatureScheme.signingOracleOn, oExp]
    split_ifs
    · dsimp only [d, g, u', us]
      rw [ProbComp.eval_bind, eval_watersSign_eq_realSig]
      simp only [ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    · simp [ProbComp.eval_pure]
  rw [ProbOracleComp.eval_run_interpret, hO, ← ProbOracleComp.runWith_eq_run_interpret]
  rw [hdec, ← PMF.bind_map, ← runWith_map (encProd encBits encBits) oExp (adversary n pkSk.1) [],
    hrunCoins (n, pkSk.1), PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  rw [runWith_map (Decoder.bits.pair Decoder.bits).decode oExp, PMF.bind_map]
  simp only [Function.comp_def, (Decoder.bits.pair Decoder.bits).decode_enc]

private theorem isCostBounded_wordQuery (op : Unit) (word : List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ : ℕ => (0 : ℕ)) (fun _ : Unit × List Bool => 1))
      (ProbOracleComp.query (op, word) : FunctionOracleComp Unit (List Bool)) 1 := by
  dsimp only [ProbOracleComp.query]
  refine (OracleComp.IsCostBounded.liftBind (Sum.inr (op, word)) pure 0
    fun x => .pure x 0).mono ?_
  simp

private theorem eufCmaRun_bank_le (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (adversary : Forger)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins Q n a b α' : ℕ) (αs : List ℕ)
    (hrunCoins : ∀ x (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary x.1 x.2) s =
        (BitString.uniformList (cCoins * ((encProd encUnary encBits x).length + 1) ^ degCoins)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits x)) s)
    (hcoins : cCoins * ((encProd encUnary encBits
      (n, (watersKeyPairOfExps P n (description n) a b α' αs).1)).length + 1) ^ degCoins ≤ Q) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let pkSk := watersKeyPairOfExps P n d a b α' αs
    let u' := (α' : ZMod p) • g
    let us := αs.map fun αi : ℕ => (αi : ZMod p) • g
    Game.advantage
      ((ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbComp.unifFin k))
        ((SignatureScheme.signingOracleOn (·.length == n) (watersSign P description) pkSk.2)))
        (adversary n pkSk.1)).run [])).bind fun out =>
          PMF.pure (watersWinPred P description n pkSk.1 out))
      (((BitString.uniformList (cCoins * ((encProd encUnary encBits
          (n, pkSk.1)).length + 1) ^ degCoins)).bind fun coins =>
        ProbOracleComp.runWith (fun req q =>
          if req.2.length == n then
            (PMF.uniformOfFintype (ZMod p)).map fun r =>
              (watersRealSigWord P d a b u' us req.2 r, req.2 :: q)
          else PMF.pure ([], q))
          ((Decoder.bits.pair Decoder.bits).decode <$>
            machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits (n, pkSk.1))) []).bind fun out =>
          PMF.pure (watersWinPred P description n pkSk.1 out)) ≤
      (Q : ℝ≥0) / 2 ^ n := by
  intro d p g pkSk u' us
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  rw [eufCmaRun_bank_left_eq P description adversary machine cCoins degCoins n a b α' αs hrunCoins,
    PMF.bind_bind]
  refine Game.advantage_bind_le_of_support _ _ _ fun coins hcoinsSup => ?_
  have hlenCoins : coins.length ≤ Q :=
    (BitString.mem_support_uniformList_iff.mp hcoinsSup).le.trans hcoins
  let prog : FunctionOracleComp Unit (List Bool × List Bool) :=
    (Decoder.bits.pair Decoder.bits).decode <$>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        coins (encProd encUnary encBits (n, pkSk.1))
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog Q :=
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (Turing.MultiTapePTM.isCostBounded_runCoins
      machine (fun op word => (ProbOracleComp.query (op, word) :
        FunctionOracleComp Unit (List Bool)))
      1 (fun op word => isCostBounded_wordQuery op word) coins _)).mono
      (by simpa using hlenCoins)
  let oPre : Unit × List Bool → StateT (List (List Bool) × List (ZMod p)) PMF (List Bool) :=
    fun req s => if req.2.length == n then
      PMF.pure (watersRealSigWord P d a b u' us req.2 (s.2.headD 0), (req.2 :: s.1, s.2.tail))
    else PMF.pure ([], s)
  let tail (rs : Fin Q → ZMod p) : Game :=
    (ProbOracleComp.runWith oPre prog ([], List.ofFn rs)).bind fun res =>
      PMF.pure (watersWinPred P description n pkSk.1 (res.1, res.2.1))
  have hp1 := (iid_bind_runWith_presampled_eq_online (·.length == n) (0 : ZMod p)
    (fun msg q r => (watersRealSigWord P d a b u' us msg r, msg :: q))
    ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod p)) prog Q hcost Q le_rfl []
    (fun out => PMF.pure (watersWinPred P description n pkSk.1 out))).symm
  have hp2 := (iid_bind_runWith_presampled_eq_online (·.length == n) (0 : ZMod p)
    (fun msg q r => (watersRealSigWord P d a b u' us msg r, msg :: q))
    (PMF.uniformOfFintype (ZMod p)) prog Q hcost Q le_rfl []
    (fun out => PMF.pure (watersWinPred P description n pkSk.1 out))).symm
  let o1 : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
    if req.2.length == n then (ProbComp.eval (P.G₀.sampleExp n d)).bind fun r =>
      PMF.pure (watersRealSigWord P d a b u' us req.2 r, req.2 :: q) else PMF.pure ([], q)
  have ho1 : (fun (req : Unit × List Bool) s => if req.2.length == n then
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod p)).bind fun r =>
        PMF.pure (watersRealSigWord P d a b u' us req.2 r, req.2 :: s)
      else PMF.pure ([], s)) = o1 := by
    funext req q; dsimp only [o1]; split_ifs <;> simp [← PMF.bind_pure_comp, PMF.bind_bind]
  have ho2 : (fun (req : Unit × List Bool) s => if req.2.length == n then
      (PMF.uniformOfFintype (ZMod p)).bind fun r =>
        PMF.pure (watersRealSigWord P d a b u' us req.2 r, req.2 :: s)
      else PMF.pure ([], s)) = fun req q =>
      if req.2.length == n then (PMF.uniformOfFintype (ZMod p)).map fun r =>
        (watersRealSigWord P d a b u' us req.2 r, req.2 :: q) else PMF.pure ([], q) := by
    funext req q; split_ifs
    · rw [← PMF.bind_pure_comp]; rfl
    · rfl
  change Game.advantage
    ((ProbOracleComp.runWith o1 prog []).bind fun out =>
      PMF.pure (watersWinPred P description n pkSk.1 out)) _ ≤ _
  rw [← ho1, hp1, ← ho2, hp2, PMF.iid_map, PMF.bind_map]
  dsimp only [Function.comp_def]
  exact P.G₀.advantage_bind_iid_sampleExp_le n d Q tail

private theorem eufCmaGame_waters_eq_sampleExp (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (adversary : Forger) (n : ℕ) :
    let d := description n
    ProbComp.eval ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun b =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun α' =>
            (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
              let pkSk := watersKeyPairOfExps P n d a b α' (List.ofFn αs)
              (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
                (fun k => StateT.lift (ProbComp.unifFin k))
                (SignatureScheme.signingOracleOn (·.length == n)
                  (watersSign P description) pkSk.2))
                (adversary n pkSk.1)).run [])).bind fun out =>
                PMF.pure (watersWinPred P description n pkSk.1 out) := by
  intro d
  dsimp only [SignatureScheme.eufCmaGame, SignatureScheme.signingOracle,
    watersSignatureScheme, watersKeyGen, watersWinPred]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_iid, pmf_norm]
  rfl

private theorem eufCmaGame_waters_real_le (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (adversary : Forger)
    {kPT : ℕ} {Control : Type}
    (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hrunCoins : ∀ x (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary x.1 x.2) s =
        (BitString.uniformList (cCoins * ((encProd encUnary encBits x).length + 1) ^ degCoins)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits x)) s) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let realBody (a b α' : ZMod p) (αs : Fin n → ZMod p) : Game :=
      let pkWord := encWatersPK ⟨n, P.G₀.encode d (a • g), P.G₀.encode d (b • g),
        P.G₀.encode d (α' • g), (List.ofFn fun i => αs i • g).map (P.G₀.encode d)⟩
      (watersRealIdealRun P description machine cCoins degCoins n a b α' αs).bind fun out =>
        PMF.pure (watersWinPred P description n pkWord out)
    Game.advantage
      (ProbComp.eval ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n))
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun b =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun α' =>
            (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
              realBody a b α' fun i => αs i) ≤ (Q : ℝ≥0) / 2 ^ n := by
  intro d p g Q realBody
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  have hpkCast (a b α' : ℕ) (αs : List ℕ) :
      (watersKeyPairOfExps P n d a b α' αs).1 =
        encWatersPK ⟨n, P.G₀.encode d ((a : ZMod p) • g), P.G₀.encode d ((b : ZMod p) • g),
          P.G₀.encode d ((α' : ZMod p) • g),
          (αs.map fun αi : ℕ => (αi : ZMod p) • g).map (P.G₀.encode d)⟩ := by
    have hus : (αs.map fun αi => P.G₀.smul (d, αi, P.G₀.encode d g)) =
        (αs.map fun αi : ℕ => (αi : ZMod p) • g).map (P.G₀.encode d) := by
      rw [List.map_map]
      refine List.map_congr_left fun αi _ => ?_
      dsimp only [Function.comp_def]
      exact P.G₀.smul_encode _ _ _
    dsimp only [watersKeyPairOfExps, g]
    rw [P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.smul_encode, hus]
  rw [eufCmaGame_waters_eq_sampleExp]
  peel_binds a b α' αs
  have hcoins := watersKeyPairOfExps_pk_length_le P description cCoins degCoins cEnc kEnc hlen
    n a b α' (List.ofFn αs) (by simp)
  have he := eufCmaRun_bank_le P description adversary machine cCoins degCoins Q n a b α'
    (List.ofFn αs) hrunCoins hcoins
  have husCast : ((List.ofFn αs).map fun αi : ℕ => (αi : ZMod p) • g) =
      List.ofFn fun i => (αs i : ZMod p) • g := by rw [List.map_ofFn]; rfl
  have heq : realBody a b α' (fun i => αs i) =
      (((BitString.uniformList (cCoins * ((encProd encUnary encBits
        (n, (watersKeyPairOfExps P n d a b α' (List.ofFn αs)).1)).length + 1) ^ degCoins)).bind
        fun coins => ProbOracleComp.runWith (fun req q =>
          if req.2.length == n then (PMF.uniformOfFintype (ZMod p)).map fun r =>
            (watersRealSigWord P d a b ((α' : ZMod p) • g)
              ((List.ofFn αs).map fun αi : ℕ => (αi : ZMod p) • g) req.2 r, req.2 :: q)
          else PMF.pure ([], q))
          ((Decoder.bits.pair Decoder.bits).decode <$>
            machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits
                (n, (watersKeyPairOfExps P n d a b α' (List.ofFn αs)).1))) []).bind
        fun out => PMF.pure (watersWinPred P description n
          (watersKeyPairOfExps P n d a b α' (List.ofFn αs)).1 out)) := by
    dsimp only [realBody, watersRealIdealRun]
    rw [hpkCast, husCast]
  rw [heq]
  exact he

private theorem eufCmaGame_waters_le_realIdeal (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (adversary : Forger)
    {kPT : ℕ} {Control : Type}
    (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hrunCoins : ∀ x (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary x.1 x.2) s =
        (BitString.uniformList (cCoins * ((encProd encUnary encBits x).length + 1) ^ degCoins)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits x)) s) :
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
    Game.advantage
      (ProbComp.eval ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n))
      (watersRealIdealGame P description machine cCoins degCoins n) ≤
      (3 + n + Q : ℝ≥0) / 2 ^ n := by
  intro Q
  let d := description n
  let p := P.G₀.order d
  let g := P.G₀.generator d
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let realBody (a b α' : ZMod p) (αs : Fin n → ZMod p) : Game :=
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (a • g), P.G₀.encode d (b • g),
      P.G₀.encode d (α' • g), (List.ofFn fun i => αs i • g).map (P.G₀.encode d)⟩
    (watersRealIdealRun P description machine cCoins degCoins n a b α' αs).bind fun out =>
      PMF.pure (watersWinPred P description n pkWord out)
  have h1 := eufCmaGame_waters_real_le P hSym description hDesc adversary machine cCoins degCoins
    cEnc kEnc n hlen hrunCoins
  have h2 : Game.advantage
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun b =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun α' =>
            (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
              realBody a b α' fun i => αs i)
      ((PMF.uniformOfFintype (ZMod p)).bind fun a =>
        (PMF.uniformOfFintype (ZMod p)).bind fun b =>
          (PMF.uniformOfFintype (ZMod p)).bind fun α' =>
            (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
              realBody a b α' fun i => αs i) ≤ 3 / 2 ^ n :=
    P.G₀.advantage_bind_sampleExp_triple_le n d fun a b α' =>
      (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
        realBody a b α' fun i => αs i
  have h3 : Game.advantage
      ((PMF.uniformOfFintype (ZMod p)).bind fun a =>
        (PMF.uniformOfFintype (ZMod p)).bind fun b =>
          (PMF.uniformOfFintype (ZMod p)).bind fun α' =>
            (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
              realBody a b α' fun i => αs i)
      (watersRealIdealGame P description machine cCoins degCoins n) ≤ (n : ℝ≥0) / 2 ^ n := by
    dsimp only [watersRealIdealGame]
    peel_binds a b α'
    rw [← PMF.iid_uniformOfFintype]
    exact P.G₀.advantage_bind_iid_sampleExp_le n d n (realBody a b α')
  game_trans using [h1, h2, h3]

private theorem watersGoodRealRun_pt_le_sim (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n K m : ℕ) (hOrd : K * m < P.G₀.order (description n))
    (hm : 0 < m) (hnK : n < K) (α β : ZMod (P.G₀.order (description n)))
    (k : Fin K) (x' : Fin m) (xs : Fin n → Fin m)
    (y' : ZMod (P.G₀.order (description n))) (ys : Fin n → ZMod (P.G₀.order (description n)))
    (c0 : WatersSimCaller P.toPairingGroupFamily)
    (hc0d : c0.groupParameters = description n)
    (hc0left : c0.leftWord = P.G₀.encode (description n) (α • P.G₀.generator (description n)))
    (hc0par : c0.params = ⟨k.val, m, x'.val, List.ofFn fun i => (xs i).val, y'.val,
      (List.ofFn fun i => ys i).map ZMod.val⟩)
    (hc0u' : c0.uPrimeWord = P.G₀.encode (description n)
      ((y' + β * ((x' : ZMod (P.G₀.order (description n))) -
        (k : ZMod (P.G₀.order (description n))) * m)) • P.G₀.generator (description n)))
    (hc0us : c0.uWords = (((List.ofFn fun i => ys i).zip (List.ofFn fun i => (xs i).val)).map
      fun q => (q.1 + β * (q.2 : ZMod (P.G₀.order (description n)))) •
        P.G₀.generator (description n)).map (P.G₀.encode (description n)))
    (prog : FunctionOracleComp Unit (List Bool × List Bool))
    (pair : (List Bool × List Bool) × List (List Bool)) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let xsL := List.ofFn fun i => (xs i).val
    let ysL := List.ofFn fun i => ys i
    let u' := (y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g
    let us := (ysL.zip xsL).map fun q => (q.1 + β * (q.2 : ZMod p)) • g
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d u', us.map (P.G₀.encode d)⟩
    let oReal : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
      if req.2.length == n then (PMF.uniformOfFintype (ZMod p)).map fun r =>
        (watersRealSigWord P d α β u' us req.2 r, req.2 :: q) else PMF.pure ([], q)
    let goodMsg (msg : List Bool) : Bool := decide (watersF m k.val x'.val xsL msg ≠ 0)
    let oSim : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
      if req.2.length == n then if goodMsg req.2 then
        (PMF.uniformOfFintype (ZMod p)).map fun ρ =>
          (watersSimReplyWord P c0 req.2 ρ.val, req.2 :: q)
      else PMF.pure ([], req.2 :: q) else PMF.pure ([], q)
    (if watersWinPred P description n pkWord pair ∧ watersF m k.val x'.val xsL pair.1.1 = 0 ∧
        ∀ M ∈ pair.2, watersF m k.val x'.val xsL M ≠ 0 then 1 else 0) *
      ProbOracleComp.runWith oReal prog [] pair ≤
    (if watersWinPred P description n pkWord ⟨pair.1, []⟩ ∧
        watersF m k.val x'.val xsL pair.1.1 = 0 then 1 else 0) *
      ProbOracleComp.runWith oSim prog [] pair := by
  intro d p g xsL ysL u' us pkWord oReal goodMsg oSim
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let simSig (msg : List Bool) (ρ : ZMod p) : List Bool := watersSimReplyWord P c0 msg ρ.val
  let shift (msg : List Bool) : ZMod p := α * (watersF m k.val x'.val xsL msg : ZMod p)⁻¹
  have hsig : ∀ msg r, msg.length = n → goodMsg msg = true →
      simSig msg (r + shift msg) = watersRealSigWord P d α β u' us msg r := fun msg r _ hgm =>
    watersSimReplyWord_eq_realSig P d n K m k.val x'.val xsL hOrd hm k.isLt hnK x'.isLt
      (by simp [xsL]) (fun x hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hx; exact (xs i).isLt)
      α β y' ysL (by simp [ysL]) c0 hc0d hc0left hc0u' hc0us hc0par msg
      (by simpa [goodMsg] using hgm) r
  by_cases hcond : watersWinPred P description n pkWord pair ∧
      watersF m k.val x'.val xsL pair.1.1 = 0 ∧
      ∀ M ∈ pair.2, watersF m k.val x'.val xsL M ≠ 0
  · have hgm : ∀ M ∈ pair.2, goodMsg M = true := fun M hM => by simp [goodMsg, hcond.2.2 M hM]
    have hwin0 : watersWinPred P description n pkWord ⟨pair.1, []⟩ = true := by
      have hw := hcond.1
      simp only [watersWinPred, Bool.and_eq_true] at hw ⊢
      exact ⟨⟨hw.1.1, by simp⟩, hw.2⟩
    have hcond2 : watersWinPred P description n pkWord ⟨pair.1, []⟩ ∧
        watersF m k.val x'.val xsL pair.1.1 = 0 := ⟨hwin0, hcond.2.1⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
      ite_eq_left_of_eq_true _ _ (eq_true hcond2), one_mul, one_mul]
    exact (runWith_oracleSim_apply_eq_real n goodMsg p (watersRealSigWord P d α β u' us)
      simSig shift hsig prog [] pair.1 pair.2 hgm).symm.le
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), zero_mul]; exact zero_le

private theorem watersGoodRealRun_le_simNoLog (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (_cCoins _degCoins n K m : ℕ) (hOrd : K * m < P.G₀.order (description n))
    (hm : 0 < m) (hnK : n < K) (α β : ZMod (P.G₀.order (description n)))
    (k : Fin K) (x' : Fin m) (xs : Fin n → Fin m)
    (y' : ZMod (P.G₀.order (description n))) (ys : Fin n → ZMod (P.G₀.order (description n)))
    (coins : List Bool) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let xsL := List.ofFn fun i => (xs i).val
    let ysL := List.ofFn fun i => ys i
    let u' := (y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g
    let us := (ysL.zip xsL).map fun q => (q.1 + β * (q.2 : ZMod p)) • g
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d u', us.map (P.G₀.encode d)⟩
    let prog := (Decoder.bits.pair Decoder.bits).decode <$>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        coins (encProd encUnary encBits (n, pkWord))
    let oReal : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
      if req.2.length == n then (PMF.uniformOfFintype (ZMod p)).map fun r =>
        (watersRealSigWord P d α β u' us req.2 r, req.2 :: q) else PMF.pure ([], q)
    let params : WatersSimParams := ⟨k.val, m, x'.val, xsL, y'.val, ysL.map ZMod.val⟩
    let c0 : WatersSimCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d (α • g), pkWord, P.G₀.encode d u', us.map (P.G₀.encode d),
        coins, params, []⟩
    let goodMsg (msg : List Bool) : Bool := decide (watersF m k.val x'.val xsL msg ≠ 0)
    let oSimNL : Unit × List Bool → StateT Unit PMF (List Bool) := fun req _ =>
      if req.2.length == n then if goodMsg req.2 then
        (PMF.uniformOfFintype (ZMod p)).map fun ρ => (watersSimReplyWord P c0 req.2 ρ.val, ())
      else PMF.pure ([], ()) else PMF.pure ([], ())
    (∑' pair : (List Bool × List Bool) × List (List Bool),
      (if watersWinPred P description n pkWord pair ∧
          watersF m k.val x'.val xsL pair.1.1 = 0 ∧
          ∀ M ∈ pair.2, watersF m k.val x'.val xsL M ≠ 0
        then 1 else 0) * ProbOracleComp.runWith oReal prog [] pair) ≤
      ((ProbOracleComp.runWith oSimNL prog ()).map Prod.fst).bind (fun res =>
        PMF.pure (decide (watersWinPred P description n pkWord ⟨res, []⟩ ∧
          watersF m k.val x'.val xsL res.1 = 0))) true := by
  intro d p g xsL ysL u' us pkWord prog oReal params c0 goodMsg oSimNL
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let simSig (msg : List Bool) (ρ : ZMod p) : List Bool := watersSimReplyWord P c0 msg ρ.val
  let oSim : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
    if req.2.length == n then if goodMsg req.2 then
      (PMF.uniformOfFintype (ZMod p)).map fun ρ => (simSig req.2 ρ, req.2 :: q)
    else PMF.pure ([], req.2 :: q) else PMF.pure ([], q)
  have hoSim : oSim = fun req q => if req.2.length == n then ((if goodMsg req.2 then
      (PMF.uniformOfFintype (ZMod p)).map (simSig req.2) else PMF.pure []).map
        fun ans => (ans, req.2 :: q)) else PMF.pure ([], q) := by
    funext req q; dsimp only [oSim]; split_ifs <;> simp [PMF.map_comp, Function.comp_def]
  have hoNL : oSimNL = fun req _ => if req.2.length == n then ((if goodMsg req.2 then
      (PMF.uniformOfFintype (ZMod p)).map (simSig req.2) else PMF.pure []).map
        fun ans => (ans, ())) else PMF.pure ([], ()) := by
    funext req q; dsimp only [oSimNL, simSig]; split_ifs <;> simp [PMF.map_comp, Function.comp_def]
  have hlog : (ProbOracleComp.runWith oSim prog []).map Prod.fst =
      (ProbOracleComp.runWith oSimNL prog ()).map Prod.fst := by
    rw [hoSim, hoNL]
    exact runWith_log_drop_map (·.length == n)
      (fun msg => if goodMsg msg then (PMF.uniformOfFintype (ZMod p)).map (simSig msg)
        else PMF.pure []) prog []
  refine (tsum_le_tsum (watersGoodRealRun_pt_le_sim P description n K m hOrd hm hnK α β k x'
    xs y' ys c0 rfl rfl rfl rfl rfl prog)).trans_eq ?_
  rw [← hlog, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.bind_apply]
  refine tsum_congr fun pair => ?_
  dsimp only [Function.comp_def]
  rw [PMF.pure_bind, PMF.pure_apply]
  by_cases h : watersWinPred P description n pkWord ⟨pair.1, []⟩ = true ∧
      watersF m k.val x'.val xsL pair.1.1 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h).symm), one_mul, mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false fun hp => h (decide_eq_true_eq.mp hp.symm)),
      zero_mul, mul_zero]
private theorem runWith_simWordStep_lt_eq (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (c0 caller : WatersSimCaller P.toPairingGroupFamily)
    (_hgrp0 : c0.groupParameters = d) (hgrp1 : caller.groupParameters = d)
    (hsec : caller.secParam = c0.secParam)
    (hrep : ∀ msg r, watersSimReplyWord P caller msg r = watersSimReplyWord P c0 msg r)
    (prog : FunctionOracleComp Unit (List Bool)) :
    ∀ st : List ℕ, (∀ r ∈ st, r < P.G₀.order d) →
      (ProbOracleComp.runWith (fun req s => if req.2.length == c0.secParam then
        PMF.pure (watersSimReplyWord P c0 req.2 (s.2.headD 0), ((), s.2.tail))
        else PMF.pure ([], s)) prog ((), st)).map Prod.fst =
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (pure (watersSimWordStep P caller req st))) prog st).map Prod.fst := by
  induction prog using OracleComp.induction with
  | pure a => intro _ _; simp [ProbOracleComp.runWith_eq_run_interpret]
  | query_bind q cont ih =>
    intro st hst
    simp only [ProbOracleComp.runWith_eq_run_interpret, PFunctor.FreeM.bind_eq_bind,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    cases q with
    | inl j =>
      simp only [OracleComp.sumHandler]; dsimp only [StateT.run, StateT.lift]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind _) (funext fun r => by
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih r st hst)
    | inr req =>
      simp only [OracleComp.sumHandler]; dsimp only [StateT.run]
      simp only [ProbComp.eval_pure, PMF.pure_bind]
      have hhead : st.headD 0 % P.G₀.order caller.groupParameters = st.headD 0 := by
        cases st with
        | nil => simp
        | cons r rs => rw [hgrp1]; exact Nat.mod_eq_of_lt (hst r List.mem_cons_self)
      have htail : ∀ r ∈ st.tail, r < P.G₀.order d := fun r hr =>
        hst r (List.mem_of_mem_tail hr)
      have hs1 : (if (req.2.length == c0.secParam) = true then
          PMF.pure (watersSimReplyWord P c0 req.2 (st.headD 0), ((), st.tail))
          else PMF.pure ([], ((), st))) =
          if (req.2.length == caller.secParam) = true then
            PMF.pure (watersSimReplyWord P caller req.2 (st.headD 0), ((), st.tail))
          else PMF.pure ([], ((), st)) := by
        rw [hsec, hrep req.2]
      have hs2 : watersSimWordStep P caller req st =
          if (req.2.length == caller.secParam) = true then
            (watersSimReplyWord P caller req.2 (st.headD 0), st.tail)
          else ([], st) := by
        dsimp only [watersSimWordStep]; rw [hhead]
      rw [hs1, hs2]
      split_ifs <;> simp only [PMF.pure_bind]
      · simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run, ProbComp.eval_pure] using
          ih _ st.tail htail
      · simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run, ProbComp.eval_pure] using
          ih [] st hst

private theorem watersSimNoLog_bank_le (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (n Q K m : ℕ) (α β : ZMod (P.G₀.order (description n)))
    (k : Fin K) (x' : Fin m) (xs : Fin n → Fin m)
    (y' : ZMod (P.G₀.order (description n))) (ys : Fin n → ZMod (P.G₀.order (description n)))
    (coins : List Bool) (bank : Fin Q → ZMod (P.G₀.order (description n))) :
    let d := description n
    let g := P.G₀.generator d
    let xsL := List.ofFn fun i => (xs i).val
    let ysL := List.ofFn fun i => ys i
    let u' := (y' + β * ((x' : ZMod (P.G₀.order d)) - (k : ZMod (P.G₀.order d)) * m)) • g
    let us := (ysL.zip xsL).map fun q => (q.1 + β * (q.2 : ZMod (P.G₀.order d))) • g
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d u', us.map (P.G₀.encode d)⟩
    let params : WatersSimParams := ⟨k.val, m, x'.val, xsL, y'.val, ysL.map ZMod.val⟩
    let c0 : WatersSimCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d (α • g), pkWord, P.G₀.encode d u', us.map (P.G₀.encode d),
        coins, params, []⟩
    let caller : WatersSimCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d (α • g), pkWord, P.G₀.encode d u', us.map (P.G₀.encode d),
        coins, params, List.ofFn fun i => (bank i).val⟩
    let runM : FunctionOracleComp Unit (List Bool) :=
      machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        coins (encProd encUnary encBits (n, pkWord))
    ((ProbOracleComp.runWith (fun req s => if req.2.length == n then
        PMF.pure (watersSimReplyWord P c0 req.2 (s.2.headD 0), ((), s.2.tail))
        else PMF.pure ([], s)) runM ((), List.ofFn fun i => (bank i).val)).bind fun s =>
      PMF.pure (decide (watersWinPred P description n pkWord
        ⟨(Decoder.bits.pair Decoder.bits).decode s.1, []⟩ ∧
        watersF m k.val x'.val xsL ((Decoder.bits.pair Decoder.bits).decode s.1).1 = 0))) true ≤
      ((ProbComp.eval ((ProbOracleComp.runState runM
        (fun req st => pure (watersSimWordStep P caller req st))).run caller.bank)).map
          fun res => decide (watersCDHWordFinish P d params res.1 =
            P.G₀.encode d ((α * β) • g))) true := by
  intro d g xsL ysL u' us pkWord params c0 caller runM
  have hc := runWith_simWordStep_lt_eq P d c0 caller rfl rfl rfl
    (watersSimReplyWord_congr_mod P caller c0 rfl rfl rfl rfl rfl rfl rfl rfl fun _ => rfl)
    runM (List.ofFn fun i => (bank i).val) fun r hr => by
      obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hr; exact ZMod.val_lt (bank i)
  dsimp only [c0] at hc
  have hwrap : ∀ {σ'} (μ : PMF (List Bool × σ')) (f : List Bool → Bool),
      (μ.bind fun s => PMF.pure (f s.1)) = (μ.map Prod.fst).bind fun w => PMF.pure (f w) := by
    intro _ μ f; rw [← PMF.bind_pure_comp, PMF.bind_bind]
    simp only [Function.comp_def, PMF.pure_bind]
  have hrhs : PMF.map (fun res : List Bool × List ℕ =>
        decide (watersCDHWordFinish P d params res.1 = P.G₀.encode d ((α * β) • g)))
      ((ProbOracleComp.runState runM
        (fun req st => pure (watersSimWordStep P caller req st))).run caller.bank).eval =
      ((ProbOracleComp.runWith (fun req s => if req.2.length == n then
        PMF.pure (watersSimReplyWord P c0 req.2 (s.2.headD 0), ((), s.2.tail))
        else PMF.pure ([], s)) runM ((), List.ofFn fun i => (bank i).val)).map Prod.fst).bind
          fun w => PMF.pure (decide (watersCDHWordFinish P d params w =
            P.G₀.encode d ((α * β) • g))) := by
    rw [ProbOracleComp.eval_runState, ← PMF.bind_pure_comp]
    dsimp only [Function.comp_def]
    rw [hwrap _ (fun w => decide (watersCDHWordFinish P d params w =
      P.G₀.encode d ((α * β) • g)))]
    exact congrArg (PMF.bind · _) hc.symm
  rw [hwrap _ (fun w => decide (watersWinPred P description n pkWord
      ((Decoder.bits.pair Decoder.bits).decode w, []) = true ∧
      watersF m k.val x'.val xsL ((Decoder.bits.pair Decoder.bits).decode w).1 = 0)), hrhs]
  refine PMF.bind_apply_mono_on_support _ _ fun res _ => ?_
  simp only [PMF.pure_apply]
  by_cases hwin : watersWinPred P description n pkWord
      ⟨(Decoder.bits.pair Decoder.bits).decode res, []⟩ ∧
      watersF m k.val x'.val xsL ((Decoder.bits.pair Decoder.bits).decode res).1 = 0
  · have hw : (((Decoder.bits.pair Decoder.bits).decode res).1.length = n ∧ True) ∧
        watersVerify P description pkWord ((Decoder.bits.pair Decoder.bits).decode res).1
          ((Decoder.bits.pair Decoder.bits).decode res).2 = true := by
      simpa [watersWinPred, Bool.and_eq_true] using hwin.1
    have hwinEq := watersCDHWordFinish_eq_cdh P hSym description n k.val m x'.val xsL
      (by simp [xsL]) α β y' ysL (by simp [ysL]) _ _ res Prod.mk.eta.symm hwin.2 hw.2
    rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hwin).symm),
      ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hwinEq).symm)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun hp => hwin (decide_eq_true_eq.mp hp.symm))]
    exact zero_le

private theorem watersSimNoLog_le_cdhFinish (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (_cCoins _degCoins n Q K m : ℕ) (hOrd : K * m < P.G₀.order (description n))
    (hm : 0 < m) (hnK : n < K) (α β : ZMod (P.G₀.order (description n)))
    (k : Fin K) (x' : Fin m) (xs : Fin n → Fin m)
    (y' : ZMod (P.G₀.order (description n))) (ys : Fin n → ZMod (P.G₀.order (description n)))
    (coins : List Bool) (hcoins : coins.length ≤ Q) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let xsL := List.ofFn fun i => (xs i).val
    let ysL := List.ofFn fun i => ys i
    let u' := (y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g
    let us := (ysL.zip xsL).map fun q => (q.1 + β * (q.2 : ZMod p)) • g
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d u', us.map (P.G₀.encode d)⟩
    let prog := (Decoder.bits.pair Decoder.bits).decode <$>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        coins (encProd encUnary encBits (n, pkWord))
    let params : WatersSimParams := ⟨k.val, m, x'.val, xsL, y'.val, ysL.map ZMod.val⟩
    let c0 : WatersSimCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d (α • g), pkWord, P.G₀.encode d u', us.map (P.G₀.encode d),
        coins, params, []⟩
    let goodMsg (msg : List Bool) : Bool := decide (watersF m k.val x'.val xsL msg ≠ 0)
    let oSimNL : Unit × List Bool → StateT Unit PMF (List Bool) := fun req _ =>
      if req.2.length == n then if goodMsg req.2 then
        (PMF.uniformOfFintype (ZMod p)).map fun ρ => (watersSimReplyWord P c0 req.2 ρ.val, ())
      else PMF.pure ([], ()) else PMF.pure ([], ())
    ((ProbOracleComp.runWith oSimNL prog ()).map Prod.fst).bind (fun res =>
      PMF.pure (decide (watersWinPred P description n pkWord ⟨res, []⟩ ∧
        watersF m k.val x'.val xsL res.1 = 0))) true ≤
      ((PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
        let caller : WatersSimCaller P.toPairingGroupFamily :=
          ⟨n, d, P.G₀.encode d (α • g), pkWord, P.G₀.encode d u', us.map (P.G₀.encode d),
            coins, params, List.ofFn fun i => (bank i).val⟩
        (ProbComp.eval ((ProbOracleComp.runState
          (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
            coins (encProd encUnary encBits (n, pkWord)))
          (fun req st => pure (watersSimWordStep P caller req st))).run caller.bank)).map
            fun res => decide (watersCDHWordFinish P d params res.1 =
              P.G₀.encode d ((α * β) • g))) true := by
  intro d p g xsL ysL u' us pkWord prog params c0 goodMsg oSimNL
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let runM : FunctionOracleComp Unit (List Bool) :=
    machine.runCoins (fun op word => ProbOracleComp.query (op, word))
      coins (encProd encUnary encBits (n, pkWord))
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) runM Q :=
    (Turing.MultiTapePTM.isCostBounded_runCoins machine
      (fun op word => (ProbOracleComp.query (op, word) : FunctionOracleComp Unit (List Bool))) 1
      (fun op word => isCostBounded_wordQuery op word) coins _).mono (by simpa using hcoins)
  have hμ : oSimNL = fun (req : Unit × List Bool) (s : Unit) =>
      if req.2.length == n then ((PMF.uniformOfFintype (ZMod p)).map ZMod.val).bind fun r =>
        have q := (watersSimReplyWord P c0 req.2 r, ()); PMF.pure (q.1, q.2)
      else PMF.pure ([], s) := by
    funext req s; dsimp only [oSimNL]; split_ifs with hlen hgm
    · rw [PMF.bind_map, ← PMF.bind_pure_comp]; rfl
    · dsimp only [watersSimReplyWord, c0, params]
      have hf0 : watersFMod m k.val x'.val xsL (P.G₀.order d) req.2 = 0 :=
        (watersFMod_eq_zero_iff hOrd.le hm k.isLt hnK x'.isLt xsL
          (by simp [xsL]) (fun x hx => by
            obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hx; exact (xs i).isLt) req.2).mpr
          (by simpa [goodMsg] using hgm)
      rw [show (watersFMod m k.val x'.val xsL (P.G₀.order d) req.2 == 0) = true from
        beq_iff_eq.mpr hf0]
      simp only [↓reduceIte, PMF.bind_const]
    · rfl
  have hpre := iid_bind_runWith_presampled_eq_online (·.length == n) 0
    (fun msg (_ : Unit) r => (watersSimReplyWord P c0 msg r, ()))
    ((PMF.uniformOfFintype (ZMod p)).map ZMod.val) runM Q hcost Q le_rfl ()
    (fun s => PMF.pure (decide (watersWinPred P description n pkWord
      ⟨(Decoder.bits.pair Decoder.bits).decode s.1, []⟩ ∧
      watersF m k.val x'.val xsL ((Decoder.bits.pair Decoder.bits).decode s.1).1 = 0)))
  have hlhs : ((ProbOracleComp.runWith oSimNL prog ()).map Prod.fst).bind (fun res =>
      PMF.pure (decide (watersWinPred P description n pkWord ⟨res, []⟩ ∧
        watersF m k.val x'.val xsL res.1 = 0))) =
      (ProbOracleComp.runWith oSimNL runM ()).bind (fun s =>
        PMF.pure (decide (watersWinPred P description n pkWord
          ⟨(Decoder.bits.pair Decoder.bits).decode s.1, []⟩ ∧
          watersF m k.val x'.val xsL ((Decoder.bits.pair Decoder.bits).decode s.1).1 = 0))) := by
    dsimp only [prog]; rw [runWith_map (Decoder.bits.pair Decoder.bits).decode oSimNL]
    simp only [← PMF.bind_pure_comp, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
    rfl
  rw [hlhs, hμ, ← hpre, PMF.iid_map, PMF.bind_map]
  exact PMF.bind_apply_mono_on_support _ _ fun bank _ =>
    watersSimNoLog_bank_le P hSym description machine n Q K m α β k x' xs y' ys coins bank

private theorem waters_coinsLen_le_budget (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (g₁ g₂ u' : P.G₀.Carrier (description n)) (us : List (P.G₀.Carrier (description n)))
    (hus : us.length = n) :
    let d := description n
    let pkWord := encWatersPK ⟨n, P.G₀.encode d g₁, P.G₀.encode d g₂, P.G₀.encode d u',
      us.map (P.G₀.encode d)⟩
    cCoins * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ degCoins ≤
      watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length := by
  intro d pkWord
  have he (x : P.G₀.Carrier d) :
      (P.G₀.encode d x).length ≤ cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc := hlen d x
  have hpkBound := @length_watersPK_le_of_bound n
    (cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc) (P.G₀.encode d g₁)
    (P.G₀.encode d g₂) (P.G₀.encode d u') (us.map (P.G₀.encode d))
    (he _) (he _) (he _) (by simpa using hus)
    (fun u hu => by rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; exact he _)
  dsimp only [pkWord]
  refine Nat.mul_le_mul_left cCoins (Nat.pow_le_pow_left ?_ degCoins)
  enc_len

private theorem realIdealPt_le_goodProb (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (α β γ : ZMod (P.G₀.order (description n)))
    (γs : Fin n → ZMod (P.G₀.order (description n))) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let K := Probability.dyadicSize n
    let m := Probability.dyadicSize (2 * Q)
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d (γ • g), (List.ofFn fun i => γs i • g).map (P.G₀.encode d)⟩
    let coinsLen := cCoins * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ degCoins
    let oReal : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
      if req.2.length == n then (PMF.uniformOfFintype (ZMod p)).map fun r =>
        (watersRealSigWord P d α β (γ • g) (List.ofFn fun i => γs i • g) req.2 r, req.2 :: q)
      else PMF.pure ([], q)
    ∀ (coins : List Bool), coins ∈ (BitString.uniformList coinsLen).support →
      ∀ (out : (List Bool × List Bool) × List (List Bool)),
      out ∈ (ProbOracleComp.runWith oReal ((Decoder.bits.pair Decoder.bits).decode <$>
        machine.runCoins (fun op word => ProbOracleComp.query (op, word))
          coins (encProd encUnary encBits (n, pkWord))) []).support →
      PMF.pure (watersWinPred P description n pkWord out) true ≤
        (2 * K * m : ℝ≥0∞) * ((PMF.uniformOfFintype (Fin K)).bind fun k =>
          (PMF.uniformOfFintype (Fin m)).bind fun x' =>
            (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
              PMF.pure (decide (watersWinPred P description n pkWord out ∧
                watersF m k.val x'.val (List.ofFn fun i => (xs i).val) out.1.1 = 0 ∧
                ∀ M ∈ out.2,
                  watersF m k.val x'.val (List.ofFn fun i => (xs i).val) M ≠ 0))) true := by
  intro d p g Q K m pkWord coinsLen oReal coins hcs out hsup
  by_cases hwin : watersWinPred P description n pkWord out = true
  · have hlenC : coins.length ≤ Q :=
      (BitString.mem_support_uniformList_iff.mp hcs).le.trans
        (waters_coinsLen_le_budget P description cCoins degCoins cEnc kEnc n hlen
          (α • g) (β • g) (γ • g) (List.ofFn fun i => γs i • g) (by simp))
    let progM : FunctionOracleComp Unit (List Bool × List Bool) :=
      (Decoder.bits.pair Decoder.bits).decode <$>
        machine.runCoins (fun op word => (ProbOracleComp.query (op, word) :
          FunctionOracleComp Unit (List Bool))) coins (encProd encUnary encBits (n, pkWord))
    have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) progM Q :=
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (Turing.MultiTapePTM.isCostBounded_runCoins
        machine (fun op word => (ProbOracleComp.query (op, word) :
          FunctionOracleComp Unit (List Bool)))
        1 (fun op word => isCostBounded_wordQuery op word) coins _)).mono (by simpa using hlenC)
    let ansLaw : List Bool → PMF (List Bool) := fun msg =>
      (PMF.uniformOfFintype (ZMod p)).map
        (watersRealSigWord P d α β (γ • g) (List.ofFn fun i => γs i • g) msg)
    have hoRealEq : oReal = fun req q => if req.2.length == n then
        (ansLaw req.2).map fun ans => (ans, req.2 :: q) else PMF.pure ([], q) := by
      funext req q; dsimp only [oReal, ansLaw]; split_ifs <;> simp [PMF.map_comp, Function.comp_def]
    rw [hoRealEq] at hsup
    have hprops := runWith_realOnline_props n ansLaw progM hcost hsup
    have hw : (out.1.1.length = n ∧ ¬out.2.contains out.1.1 = true) ∧
        watersVerify P description pkWord out.1.1 out.1.2 = true := by
      simpa [watersWinPred, Bool.and_eq_true] using hwin
    have hinv := inv_le_prob_watersGood (n := n) (K := K) (m := m) (Probability.dyadicSize_pos _)
      (Probability.lt_dyadicSize _) hw.1.1 hprops.1
      (by simpa [List.contains_iff_mem] using hw.1.2)
      ((Nat.mul_le_mul_left 2 hprops.2).trans (Probability.lt_dyadicSize _).le)
    have hpos2Km : (0 : ℝ) < 2 * K * m := by
      have := Probability.dyadicSize_pos (2 * Q)
      have := lt_of_le_of_lt (Nat.zero_le n) (Probability.lt_dyadicSize n)
      positivity
    have henn := ENNReal.ofReal_le_ofReal hinv
    rw [one_div, ENNReal.ofReal_inv_of_pos hpos2Km, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] at henn
    have hne0 : (2 * (K : ℝ≥0∞) * m) ≠ 0 := by
      have := Probability.dyadicSize_pos (2 * Q)
      have := lt_of_le_of_lt (Nat.zero_le n) (Probability.lt_dyadicSize n)
      positivity
    have hmul := mul_le_mul_of_nonneg_left henn (zero_le : (0 : ℝ≥0∞) ≤ 2 * K * m)
    rw [ENNReal.mul_inv_cancel hne0 (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) (by simp)) (by simp))] at hmul
    simpa only [PMF.pure_apply, hwin, true_and, ↓reduceIte] using hmul
  · simp [hwin]

private theorem mul_bind_four_apply {A B C Ω : Type}
    (c : ℝ≥0∞) (μA : PMF A) (μB : PMF B) (μC : PMF C) (μ : PMF Ω)
    (f : A → B → C → Ω → Game) :
    c * (μA.bind fun a => μB.bind fun b => μC.bind fun cc => μ.bind (f a b cc)) true =
      ∑' w, c * (∑' a, μA a * ∑' b, μB b * ∑' cc, μC cc * (μ w * f a b cc w true)) := by
  have hcomm : (μA.bind fun a => μB.bind fun b => μC.bind fun cc => μ.bind (f a b cc)) =
      μ.bind fun w => μA.bind fun a => μB.bind fun b => μC.bind fun cc => f a b cc w := by
    simp_rw [PMF.bind_comm μC μ, PMF.bind_comm μB μ, PMF.bind_comm μA μ]
  rw [hcomm, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => congrArg (c * ·) ?_
  rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [mul_left_comm, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine congrArg (μA a * ·) (tsum_congr fun b => ?_)
  rw [mul_left_comm, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine congrArg (μB b * ·) (tsum_congr fun cc => ?_)
  rw [mul_left_comm]

private theorem pmf_bind_le_mul_bind_four {A B C Ω : Type}
    (c : ℝ≥0∞) (μA : PMF A) (μB : PMF B) (μC : PMF C) (μ : PMF Ω)
    (g : Ω → Game) (f : A → B → C → Ω → Game)
    (h : ∀ w ∈ μ.support, g w true ≤ c * (μA.bind fun a => μB.bind fun b =>
      μC.bind fun cc => f a b cc w) true) :
    (μ.bind g) true ≤ c * (μA.bind fun a => μB.bind fun b => μC.bind fun cc =>
      μ.bind (f a b cc)) true := by
  rw [PMF.bind_apply, mul_bind_four_apply c μA μB μC μ f]
  refine tsum_le_tsum fun w => ?_
  by_cases hw : w ∈ μ.support
  · have hle := mul_le_mul_of_nonneg_left (h w hw) (zero_le : (0 : ℝ≥0∞) ≤ μ w)
    refine hle.trans_eq ?_
    rw [mul_left_comm, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine congrArg (c * ·) (tsum_congr fun a => ?_)
    rw [mul_left_comm, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine congrArg (μA a * ·) (tsum_congr fun b => ?_)
    rw [mul_left_comm, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine congrArg (μB b * ·) (tsum_congr fun cc => ?_)
    rw [mul_left_comm]
  · simp [show μ w = 0 by simpa [PMF.mem_support_iff] using hw]

private theorem pmf_bind_two_le_mul {A B : Type} (c : ℝ≥0∞) (μA : PMF A) (μB : PMF B)
    (F G : A → B → Game) (h : ∀ a b, F a b true ≤ c * G a b true) :
    (μA.bind fun a => μB.bind fun b => F a b) true ≤
      c * (μA.bind fun a => μB.bind fun b => G a b) true := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  rw [mul_left_comm, PMF.bind_apply, PMF.bind_apply]
  conv_rhs => rw [← ENNReal.tsum_mul_left]
  refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun b => ?_) (zero_le : (0 : ℝ≥0∞) ≤ _)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h a b) zero_le

private theorem realIdealInner_le_goodSum (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (α β γ : ZMod (P.G₀.order (description n)))
    (γs : Fin n → ZMod (P.G₀.order (description n))) :
    let d := description n
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let K := Probability.dyadicSize n
    let m := Probability.dyadicSize (2 * Q)
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d (γ • g), (List.ofFn fun i => γs i • g).map (P.G₀.encode d)⟩
    ((watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind
      fun out => PMF.pure (watersWinPred P description n pkWord out)) true ≤
      (2 * K * m : ℝ≥0∞) *
        ((PMF.uniformOfFintype (Fin K)).bind fun k =>
          (PMF.uniformOfFintype (Fin m)).bind fun x' =>
            (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
              (watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind
                fun out => PMF.pure (decide (watersWinPred P description n pkWord out ∧
                  watersF m k.val x'.val (List.ofFn fun i => (xs i).val) out.1.1 = 0 ∧
                  ∀ M ∈ out.2,
                    watersF m k.val x'.val (List.ofFn fun i => (xs i).val) M ≠ 0))) true := by
  intro d g Q K m pkWord
  let p := P.G₀.order d
  let coinsLen := cCoins * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ degCoins
  let oReal : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
    if req.2.length == n then (PMF.uniformOfFintype (ZMod p)).map fun r =>
      (watersRealSigWord P d α β (γ • g) (List.ofFn fun i => γs i • g) req.2 r, req.2 :: q)
    else PMF.pure ([], q)
  let prog (coins : List Bool) : FunctionOracleComp Unit (List Bool × List Bool) :=
    (Decoder.bits.pair Decoder.bits).decode <$>
      machine.runCoins (fun op word => (ProbOracleComp.query (op, word) :
        FunctionOracleComp Unit (List Bool))) coins (encProd encUnary encBits (n, pkWord))
  have hpt := realIdealPt_le_goodProb P description machine cCoins degCoins cEnc kEnc n hlen
    α β γ γs
  rw [watersRealIdealRun]
  have h1 : ∀ coins ∈ (BitString.uniformList coinsLen).support,
      ((ProbOracleComp.runWith oReal (prog coins) []).bind fun out =>
        PMF.pure (watersWinPred P description n pkWord out)) true ≤
      (2 * K * m : ℝ≥0∞) * ((PMF.uniformOfFintype (Fin K)).bind fun k =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
            (ProbOracleComp.runWith oReal (prog coins) []).bind fun out =>
              PMF.pure (decide (watersWinPred P description n pkWord out ∧
                watersF m k.val x'.val (List.ofFn fun i => (xs i).val) out.1.1 = 0 ∧
                ∀ M ∈ out.2,
                  watersF m k.val x'.val (List.ofFn fun i => (xs i).val) M ≠ 0))) true :=
    fun coins hcs => pmf_bind_le_mul_bind_four (2 * K * m : ℝ≥0∞)
      (PMF.uniformOfFintype (Fin K)) (PMF.uniformOfFintype (Fin m))
      (PMF.uniformOfFintype (Fin n → Fin m)) (ProbOracleComp.runWith oReal (prog coins) []) _ _
      (hpt coins hcs)
  simp_rw [PMF.bind_bind]
  exact pmf_bind_le_mul_bind_four (2 * K * m : ℝ≥0∞)
    (PMF.uniformOfFintype (Fin K)) (PMF.uniformOfFintype (Fin m))
    (PMF.uniformOfFintype (Fin n → Fin m)) (BitString.uniformList coinsLen) _ _ h1

private theorem watersRealIdealShift_fixedU (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hOrd : Probability.dyadicSize n *
      Probability.dyadicSize (2 * watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.G₀.encDesc (description n)).length) < P.G₀.order (description n))
    (α β : ZMod (P.G₀.order (description n))) (k : Fin (Probability.dyadicSize n))
    (x' : Fin (Probability.dyadicSize
      (2 * watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length)))
    (xs : Fin n → Fin (Probability.dyadicSize
      (2 * watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length)))
    (y' : ZMod (P.G₀.order (description n))) (ys : Fin n → ZMod (P.G₀.order (description n))) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let m := Probability.dyadicSize (2 * Q)
    let u' := (y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g
    let us := List.ofFn fun i => (ys i + β * ((xs i).val : ZMod p)) • g
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d u', us.map (P.G₀.encode d)⟩
    (watersRealIdealRun P description machine cCoins degCoins n α β
        (y' + β * ((x' : ZMod p) - (k : ZMod p) * m))
        (fun i => ys i + β * ((xs i).val : ZMod p)) |>.bind
      fun out => PMF.pure (decide (watersWinPred P description n pkWord out ∧
        watersF m k.val x'.val (List.ofFn fun i => (xs i).val) out.1.1 = 0 ∧
        ∀ M ∈ out.2, watersF m k.val x'.val (List.ofFn fun i => (xs i).val) M ≠ 0))) true ≤
      ((PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
        (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d
          (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g))
          Q k.val m x'.val (List.ofFn fun i => (xs i).val)
          y'.val (List.ofFn fun i => (ys i).val)
          (List.ofFn fun i => (bank i).val))).map fun guess =>
          decide (guess = P.G₀.encode d ((α * β) • g))) true := by
  intro d p g Q m u' us pkWord
  let xsL := List.ofFn fun i => (xs i).val
  let ysL := List.ofFn fun i => ys i
  let usZip := (ysL.zip xsL).map fun q => (q.1 + β * (q.2 : ZMod p)) • g
  have hus : us = usZip := List.ext_getElem (by simp [us, usZip, xsL, ysL]) fun i _ _ => by
    simp [us, usZip, xsL, ysL, List.getElem_zip]
  let pkZ := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
    P.G₀.encode d u', usZip.map (P.G₀.encode d)⟩
  have hpkZ : pkWord = pkZ := congrArg encWatersPK (by simp only [hus])
  let coinsLen := cCoins * ((encProd encUnary encBits (n, pkZ)).length + 1) ^ degCoins
  have hcoinsLen : coinsLen ≤ Q := waters_coinsLen_le_budget P description cCoins degCoins
    cEnc kEnc n hlen (α • g) (β • g) u' usZip (by simp [usZip, xsL, ysL])
  have hpkSim : watersSimPKWord P d n (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g))
      k.val m x'.val y'.val xsL (ysL.map ZMod.val) = pkZ :=
    watersSimPKWord_eq P d n α β y' ysL k.val m x'.val xsL
  have hdecU : (watersPKDecoder.decode pkZ).uPrimeWord = P.G₀.encode d u' ∧
      (watersPKDecoder.decode pkZ).uWords = usZip.map (P.G₀.encode d) := by
    simp only [pkZ, watersPKDecoder.decode_enc, and_self]
  have hysMap : ysL.map ZMod.val = List.ofFn fun i => (ys i).val := List.map_ofFn
  have hfin : (BitString.uniformList coinsLen).bind (fun coins =>
      (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
        let params : WatersSimParams := ⟨k.val, m, x'.val, xsL, y'.val, ysL.map ZMod.val⟩
        let caller : WatersSimCaller P.toPairingGroupFamily :=
          ⟨n, d, P.G₀.encode d (α • g), pkZ, P.G₀.encode d u', usZip.map (P.G₀.encode d),
            coins, params, List.ofFn fun i => (bank i).val⟩
        (ProbComp.eval ((ProbOracleComp.runState
          (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
            coins (encProd encUnary encBits (n, pkZ)))
          (fun req st => pure (watersSimWordStep P caller req st))).run caller.bank)).map
            fun res => decide (watersCDHWordFinish P d params res.1 =
              P.G₀.encode d ((α * β) • g))) =
      (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
        (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d
          (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g)) Q k.val m x'.val xsL y'.val
          (List.ofFn fun i => (ys i).val) (List.ofFn fun i => (bank i).val))).map fun guess =>
          decide (guess = P.G₀.encode d ((α * β) • g)) := by
    pmf_swap with bank
    dsimp only [watersCDHWordTail]
    rw [← hysMap, hpkSim, hdecU.1, hdecU.2]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      ← PMF.bind_pure_comp, pmf_norm]
    rfl
  rw [← hfin, hpkZ]
  dsimp only [watersRealIdealRun]
  simp only [show (List.ofFn fun i =>
    (ys i + β * ((xs i).val : ZMod (P.G₀.order (description n)))) •
      P.G₀.generator (description n)) = usZip from hus, PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support (BitString.uniformList coinsLen) _ fun coins hcs => ?_
  have h12 := (watersGoodRealRun_le_simNoLog P description machine cCoins degCoins n
    (Probability.dyadicSize n) (Probability.dyadicSize (2 * Q)) hOrd (Probability.dyadicSize_pos _)
    (Probability.lt_dyadicSize _) α β k x' xs y' ys coins).trans
    (watersSimNoLog_le_cdhFinish P hSym description machine cCoins degCoins n Q
    (Probability.dyadicSize n) (Probability.dyadicSize (2 * Q)) hOrd (Probability.dyadicSize_pos _)
    (Probability.lt_dyadicSize _) α β k x' xs y' ys coins
    ((BitString.mem_support_uniformList_iff.mp hcs).le.trans hcoinsLen))
  rw [PMF.bind_apply]
  refine le_trans (le_of_eq (tsum_congr fun pair => ?_)) h12
  rw [PMF.pure_apply, mul_comm]
  dsimp only [pkZ, u', usZip, xsL, ysL, m, d, g]
  simp only [eq_comm (a := true), decide_eq_true_eq]

private theorem watersRealIdealShift_le_simNoLog (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hOrd : Probability.dyadicSize n *
      Probability.dyadicSize (2 * watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.G₀.encDesc (description n)).length) < P.G₀.order (description n))
    (α β : ZMod (P.G₀.order (description n))) (k : Fin (Probability.dyadicSize n))
    (x' : Fin (Probability.dyadicSize
      (2 * watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length)))
    (xs : Fin n → Fin (Probability.dyadicSize
      (2 * watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length))) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let m := Probability.dyadicSize (2 * Q)
    ((PMF.uniformOfFintype (ZMod p)).bind fun γ =>
      (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun γs =>
        let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
          P.G₀.encode d (γ • g), (List.ofFn fun i => γs i • g).map (P.G₀.encode d)⟩
        (watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind
          fun out => PMF.pure (decide (watersWinPred P description n pkWord out ∧
            watersF m k.val x'.val (List.ofFn fun i => (xs i).val) out.1.1 = 0 ∧
            ∀ M ∈ out.2, watersF m k.val x'.val (List.ofFn fun i => (xs i).val) M ≠ 0))) true ≤
      ((PMF.uniformOfFintype (ZMod p)).bind fun y' =>
        (PMF.iid (PMF.uniformOfFintype (ZMod p)) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
            (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d
              (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g))
              Q k.val m x'.val (List.ofFn fun i => (xs i).val)
              y'.val (List.ofFn fun i => (ys i).val)
              (List.ofFn fun i => (bank i).val))).map fun guess =>
              decide (guess = P.G₀.encode d ((α * β) • g))) true := by
  intro d p g Q m
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  rw [← PMF.uniformOfFintype_bind_equiv
    (Equiv.addRight (β * ((x' : ZMod p) - (k : ZMod p) * m)))]
  refine PMF.bind_apply_mono_on_support _ _ fun y' _ => ?_
  rw [← PMF.uniformOfFintype_bind_equiv
    (Equiv.piCongrRight fun i => Equiv.addRight (β * ((xs i).val : ZMod p))),
    ← PMF.iid_uniformOfFintype n]
  refine PMF.bind_apply_mono_on_support _ _ fun ys _ => ?_
  exact watersRealIdealShift_fixedU P hSym description machine cCoins degCoins cEnc kEnc n hlen
    hOrd α β k x' xs y' ys

private theorem realIdeal_alphaBeta_le_simNoLog (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hOrd : Probability.dyadicSize n *
      Probability.dyadicSize (2 * watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.G₀.encDesc (description n)).length) < P.G₀.order (description n))
    (α β : ZMod (P.G₀.order (description n))) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let K := Probability.dyadicSize n
    let m := Probability.dyadicSize (2 * Q)
    ((PMF.uniformOfFintype (ZMod p)).bind fun γ =>
      (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun γs =>
        let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
          P.G₀.encode d (γ • g), (List.ofFn fun i => γs i • g).map (P.G₀.encode d)⟩
        (watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind
          fun out => PMF.pure (watersWinPred P description n pkWord out)) true ≤
      (2 * K * m : ℝ≥0∞) * ((PMF.uniformOfFintype (Fin K)).bind fun k =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
            (PMF.uniformOfFintype (ZMod p)).bind fun y' =>
              (PMF.iid (PMF.uniformOfFintype (ZMod p)) n).bind fun ys =>
                (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
                  (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d
                    (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g))
                    Q k.val m x'.val (List.ofFn fun i => (xs i).val)
                    y'.val (List.ofFn fun i => (ys i).val)
                    (List.ofFn fun i => (bank i).val))).map fun guess =>
                    decide (guess = P.G₀.encode d ((α * β) • g))) true := by
  intro d p g Q K m
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let innerBody (γ : ZMod p) (γs : Fin n → ZMod p) (k : Fin K) (x' : Fin m)
      (xs : Fin n → Fin m) : Game :=
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d (γ • g), (List.ofFn fun i => γs i • g).map (P.G₀.encode d)⟩
    (watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind
      fun out => PMF.pure (decide (watersWinPred P description n pkWord out ∧
        watersF m k.val x'.val (List.ofFn fun i => (xs i).val) out.1.1 = 0 ∧
        ∀ M ∈ out.2, watersF m k.val x'.val (List.ofFn fun i => (xs i).val) M ≠ 0))
  have ha1 := pmf_bind_two_le_mul (2 * K * m : ℝ≥0∞)
    (PMF.uniformOfFintype (ZMod p)) (PMF.uniformOfFintype (Fin n → ZMod p)) _ _
    fun γ γs => realIdealInner_le_goodSum P description machine cCoins degCoins cEnc kEnc n hlen
      α β γ γs
  have hcomm :
      ((PMF.uniformOfFintype (ZMod p)).bind fun γ =>
        (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun γs =>
          (PMF.uniformOfFintype (Fin K)).bind fun k =>
            (PMF.uniformOfFintype (Fin m)).bind fun x' =>
              (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
                innerBody γ γs k x' xs) =
      ((PMF.uniformOfFintype (Fin K)).bind fun k =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
            (PMF.uniformOfFintype (ZMod p)).bind fun γ =>
              (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun γs =>
                innerBody γ γs k x' xs) := by
    pmf_swap
  have ha := ha1.trans_eq (congrArg (fun ν : Game => (2 * K * m : ℝ≥0∞) * ν true) hcomm)
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  simpa only [← PMF.bind_apply] using
    PMF.bind_apply_mono_on_support _ _ fun k _ =>
      PMF.bind_apply_mono_on_support _ _ fun x' _ =>
        PMF.bind_apply_mono_on_support _ _ fun xs _ =>
          watersRealIdealShift_le_simNoLog P hSym description machine cCoins degCoins cEnc kEnc
            n hlen hOrd α β k x' xs

private theorem realIdeal_le_simIdeal (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hOrd : Probability.dyadicSize n *
      Probability.dyadicSize (2 * watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.G₀.encDesc (description n)).length) < P.G₀.order (description n)) :
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
    let K := Probability.dyadicSize n
    let m := Probability.dyadicSize (2 * Q)
    (Game.succProbability (watersRealIdealGame P description machine cCoins degCoins n) : ℝ) ≤
      2 * (K : ℝ) * m *
        (Game.succProbability
          (watersSimNoLogGame P description machine cCoins degCoins cEnc kEnc n) : ℝ) := by
  intro Q K m
  let d := description n
  let p := P.G₀.order d
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  have henn : (watersRealIdealGame P description machine cCoins degCoins n true) ≤
      (2 * K * m : ℝ≥0∞) *
        (watersSimNoLogGame P description machine cCoins degCoins cEnc kEnc n true) :=
    pmf_bind_two_le_mul (2 * K * m : ℝ≥0∞) (PMF.uniformOfFintype (ZMod p))
      (PMF.uniformOfFintype (ZMod p)) _ _
      (realIdeal_alphaBeta_le_simNoLog P hSym description machine cCoins degCoins cEnc kEnc n hlen
        hOrd)
  rw [Game.coe_succProbability, Game.coe_succProbability]
  ennreal_to_real at henn
  simpa only [mul_assoc] using henn

private theorem simIdealInner_sampleExp_congr (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n Q k m x' : ℕ) (uWord vWord target : List Bool) (xsL : List ℕ) :
    ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
      (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q).bind fun bank =>
          (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord
            Q k m x' xsL y' (List.ofFn ys) (List.ofFn bank))).map fun guess =>
            decide (guess = target)) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
          (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q).bind fun bank =>
            (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord
              Q k m x' xsL (y' : ZMod (P.G₀.order d)).val
              (List.ofFn fun i => (ys i : ZMod (P.G₀.order d)).val)
              (List.ofFn fun i => (bank i : ZMod (P.G₀.order d)).val))).map fun guess =>
              decide (guess = target)) := by
  refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun y' =>
    congrArg (PMF.bind (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n)) (funext fun ys =>
      congrArg (PMF.bind (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q)) (funext fun bank => ?_)))
  have he := watersCDHWordTail_eval_cast_eq P machine cCoins degCoins n d uWord vWord
    Q k m x' xsL y' (List.ofFn ys) (List.ofFn bank)
  have hysCast : ((List.ofFn ys).map fun yi : ℕ => (yi : ZMod (P.G₀.order d)).val) =
      List.ofFn fun i => (ys i : ZMod (P.G₀.order d)).val := by rw [List.map_ofFn]; rfl
  have hbankCast : ((List.ofFn bank).map fun ri : ℕ => (ri : ZMod (P.G₀.order d)).val) =
      List.ofFn fun i => (bank i : ZMod (P.G₀.order d)).val := by rw [List.map_ofFn]; rfl
  rw [hysCast, hbankCast] at he
  rw [he]

private theorem simIdealInner_le_cdhWord (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ) (α β : ZMod (P.G₀.order (description n)))
    (k : Fin (Probability.dyadicSize n))
    (x' : Fin (Probability.dyadicSize
      (2 * watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length)))
    (xs : Fin n → Fin (Probability.dyadicSize
      (2 * watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length))) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let m := Probability.dyadicSize (2 * Q)
    let uWord := P.G₀.encode d (α • g)
    let vWord := P.G₀.encode d (β • g)
    let xsL := List.ofFn fun i => (xs i).val
    Game.advantage
      ((PMF.uniformOfFintype (ZMod p)).bind fun y' =>
        (PMF.iid (PMF.uniformOfFintype (ZMod p)) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
            (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord
              Q k.val m x'.val xsL y'.val (List.ofFn fun i => (ys i).val)
              (List.ofFn fun i => (bank i).val))).map fun guess =>
              decide (guess = P.G₀.encode d ((α * β) • g)))
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
          (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q).bind fun bank =>
            (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord
              Q k.val m x'.val xsL y' (List.ofFn ys) (List.ofFn bank))).map fun guess =>
              decide (guess = P.G₀.encode d ((α * β) • g))) ≤
      (1 + n + Q : ℝ≥0) / 2 ^ n := by
  intro d p g Q m uWord vWord xsL
  let tail (y' : ZMod (P.G₀.order d)) (ys : Fin n → ZMod (P.G₀.order d))
      (bank : Fin Q → ZMod (P.G₀.order d)) : Game :=
    (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord
      Q k.val m x'.val xsL y'.val (List.ofFn fun i => (ys i).val)
      (List.ofFn fun i => (bank i).val))).map fun guess =>
      decide (guess = P.G₀.encode d ((α * β) • g))
  rw [simIdealInner_sampleExp_congr P d machine cCoins degCoins n Q k.val m x'.val uWord vWord
    (P.G₀.encode d ((α * β) • g)) xsL]
  have h1 : Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y' =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank => tail y' ys bank)
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
            tail (y' : ZMod (P.G₀.order d)) ys bank) ≤ 1 / 2 ^ n :=
    (Game.advantage_comm _ _).trans_le (P.G₀.advantage_bind_sampleExp_le n d fun y' =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) n).bind fun ys =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
          tail y' ys bank)
  have h2 : Game.advantage
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
            tail (y' : ZMod (P.G₀.order d)) ys bank)
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
            tail (y' : ZMod (P.G₀.order d)) (fun i => (ys i : ZMod (P.G₀.order d))) bank) ≤
      (n : ℝ≥0) / 2 ^ n :=
    Game.advantage_bind_le_nnreal (ProbComp.eval (P.G₀.sampleExp n d)) _ _ fun y' =>
      (Game.advantage_comm _ _).trans_le (P.G₀.advantage_bind_iid_sampleExp_le n d n fun ys =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
          tail (y' : ZMod (P.G₀.order d)) ys bank)
  have h3 : Game.advantage
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
            tail (y' : ZMod (P.G₀.order d)) (fun i => (ys i : ZMod (P.G₀.order d))) bank)
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
          (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q).bind fun bank =>
            tail (y' : ZMod (P.G₀.order d)) (fun i => (ys i : ZMod (P.G₀.order d)))
              (fun i => (bank i : ZMod (P.G₀.order d)))) ≤ (Q : ℝ≥0) / 2 ^ n := by
    peel_binds y' ys
    exact (Game.advantage_comm _ _).trans_le
      (P.G₀.advantage_bind_iid_sampleExp_le n d Q fun bank =>
        tail (y' : ZMod (P.G₀.order d)) (fun i => (ys i : ZMod (P.G₀.order d))) bank)
  change Game.advantage ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y' =>
    (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) n).bind fun ys =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
        tail y' ys bank) _ ≤ _
  game_trans using [h1, h2, h3]

private theorem simIdeal_le_cdhWordGame (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ) :
    let advWord := watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
    Game.advantage
      (watersSimNoLogGame P description machine cCoins degCoins cEnc kEnc n)
      (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) ≤
      (1 + n + Q : ℝ≥0) / 2 ^ n := by
  intro advWord Q
  let d := description n
  let g := P.G₀.generator d
  let K := Probability.dyadicSize n
  let m := Probability.dyadicSize (2 * Q)
  have hcdh : P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (PMF.uniformOfFintype (Fin K)).bind fun k =>
            (PMF.uniformOfFintype (Fin m)).bind fun x' =>
              (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
                (ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
                  (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
                    (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q).bind fun bank =>
                      (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d
                        (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g))
                        Q k.val m x'.val (List.ofFn fun i => (xs i).val)
                        y' (List.ofFn ys) (List.ofFn bank))).map fun guess =>
                        decide (guess = P.G₀.encode d ((α * β) • g)) := by
    dsimp only [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup,
      advWord, watersCDHWordAdversary, watersSimReplay, watersCDHWordTail, K, m, d, g, Q]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_sampleDyadicIndex,
      ProbComp.eval_replicate_iid, ProbComp.eval_pure, PMF.iid_map, PMF.iid_uniformOfFintype,
      pmf_norm]
    pmf_swap
  rw [hcdh]
  dsimp only [watersSimNoLogGame]
  peel_binds α β k x' xs
  exact simIdealInner_le_cdhWord P description machine cCoins degCoins cEnc kEnc n α β k x' xs

private theorem succProbability_eufCmaGame_waters_le (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (adversary : Forger)
    {kPT : ℕ} {Control : Type}
    (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hrunCoins : ∀ a (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary a.1 a.2) s =
        (BitString.uniformList (cCoins * ((encProd encUnary encBits a).length + 1) ^ degCoins)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits a)) s)
    (hOrd : Probability.dyadicSize n *
      Probability.dyadicSize (2 * watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.G₀.encDesc (description n)).length) < P.G₀.order (description n)) :
    let advWord := watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
    let K := Probability.dyadicSize n
    let m := Probability.dyadicSize (2 * Q)
    (Game.succProbability (ProbComp.eval
        ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n)) : ℝ) ≤
      2 * (K : ℝ) * m *
        ((Game.succProbability
          (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) : ℝ) +
          (1 + n + Q : ℝ) / 2 ^ n) + (3 + n + Q : ℝ) / 2 ^ n := by
  intro advWord Q K m
  have hadv1 : (Game.succProbability (ProbComp.eval
        ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n)) : ℝ) ≤
      (Game.succProbability (watersRealIdealGame P description machine cCoins degCoins n) : ℝ) +
        (3 + n + Q : ℝ) / 2 ^ n := by
    have hdiff : (Game.succProbability (ProbComp.eval
          ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n)) : ℝ) -
        (Game.succProbability (watersRealIdealGame P description machine cCoins degCoins n) : ℝ) ≤
        Game.advantage (ProbComp.eval ((watersSignatureScheme P hSym description hDesc).eufCmaGame
          adversary n)) (watersRealIdealGame P description machine cCoins degCoins n) :=
      (le_abs_self _).trans_eq (Game.coe_advantage _ _).symm
    have hle : (Game.advantage
        (ProbComp.eval ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n))
        (watersRealIdealGame P description machine cCoins degCoins n) : ℝ) ≤
        (3 + n + Q : ℝ) / 2 ^ n := by
      exact_mod_cast eufCmaGame_waters_le_realIdeal P hSym description hDesc adversary machine
        cCoins degCoins cEnc kEnc n hlen hrunCoins
    linarith
  have hreal := realIdeal_le_simIdeal P hSym description machine cCoins degCoins cEnc kEnc n hlen
    hOrd
  have hadv2 : (Game.succProbability
        (watersSimNoLogGame P description machine cCoins degCoins cEnc kEnc n) : ℝ) ≤
      (Game.succProbability
        (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) : ℝ) +
        (1 + n + Q : ℝ) / 2 ^ n := by
    have hdiff : (Game.succProbability
          (watersSimNoLogGame P description machine cCoins degCoins cEnc kEnc n) : ℝ) -
        (Game.succProbability (P.G₀.cdhWordGame
          (fun j => PMF.pure (description j)) advWord n) : ℝ) ≤
        Game.advantage (watersSimNoLogGame P description machine cCoins degCoins cEnc kEnc n)
          (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) :=
      (le_abs_self _).trans_eq (Game.coe_advantage _ _).symm
    have hle : (Game.advantage
        (watersSimNoLogGame P description machine cCoins degCoins cEnc kEnc n)
        (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) : ℝ) ≤
        (1 + n + Q : ℝ) / 2 ^ n := by
      exact_mod_cast simIdeal_le_cdhWordGame P description machine cCoins degCoins cEnc kEnc n
    linarith
  nlinarith [show (0 : ℝ) ≤ 2 * (K : ℝ) * m by positivity]

/-- **Adaptive EUF-CMA security of the fixed-length `watersSignatureScheme` in the standard model**:
if `P.G₀.CDH (fun n => PMF.pure (description n))` holds for a symmetric pairing group family `P`
(`hSym : P.G₁ = P.G₀.self`) and a deterministic polynomial-time group-description family
`description : ℕ → P.G₀.Desc` (`hDesc`), then `watersSignatureScheme P hSym description hDesc` is
`SignatureScheme.EUFCMA`-secure under `P.G₀.CDH` alone (no random oracle or auxiliary hardness
assumptions; cf. `CDH.eufCma_watersWordScheme`, which additionally uses `hH : HashFamily H`).

* **Literature correspondence (Waters, EUROCRYPT 2005, §7.1 and §7.2, Theorem 2 + following
  paragraph, p. 125):** §7.1 gives the fixed-length construction and §7.2 states the security
  result and sketches how the reduction differs from IBE; the published Theorem 2 statement prints
  a concrete decisional-BDH bound, while the immediately
  following paragraph notes that an existential forgery solves CDH directly and that no artificial
  abort step is needed. This theorem formalizes that CDH claim via an abort-free counting reduction
  as an unregistered theorem/step rather than Theorem 2's literal decisional-BDH bound.
* **Source-to-Lean mapping:** symmetric pairing `G × G → G_T` ↦ `P : DecodablePairingGroupFamily`
  with `hSym : P.G₁ = P.G₀.self`; setup at `n` ↦ `fun n => PMF.pure (description n)` via `hDesc`;
  fixed message length `n` ↦ `n`-bit `List Bool` messages in `SignatureScheme` (`msg.length = n`);
  admitted forgers ↦ uniform strict oracle-PPT word forgers
  (`IsOraclePPT (encProd encBits encBits)` in `SignatureScheme.EUFCMA`); conclusion ↦ asymptotic
  `Negligible` forgery probability matching asymptotic `P.G₀.CDH`.
* **Formalization-specific setup choices:** dyadic bounds `K n = Probability.dyadicSize n` and
  `m n = Probability.dyadicSize (2 * Q n)` for the replay query budget `Q n = watersQueryBudget ...`
  from `IsOraclePPTOn.exists_savedCoins`; `P.G₀.sampleExp` sampling (contributing negligible gaps
  `(1 + n + Q n) / 2 ^ n` and `(3 + n + Q n) / 2 ^ n`); canonical bit-string encodings/decoders and
  `watersSanitizeElem` for unconditional word-length bounds; a pre-sampled bank of `Q` signing
  exponents in `watersCDHWordAdversary`; and `eventually_lt_order_of_cdh` deriving `K n * m n < p`
  eventually from `P.G₀.CDH`. -/
theorem CDH.eufCma_watersSignatureScheme (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (hCDH : P.G₀.CDH fun n => PMF.pure (description n)) :
    (watersSignatureScheme P hSym description hDesc).EUFCMA := by
  apply SignatureScheme.EUFCMA.of_negligible
  intro adversary hadversary
  obtain ⟨cEnc, kEnc, hlen⟩ := P.G₀.exists_length_encode_le
  obtain ⟨kPT, Control, hfin, machine, cCoins, degCoins, _, hrunCoins⟩ :=
    hadversary.on.exists_savedCoins
  let Q (n : ℕ) : ℕ :=
    watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
  let K (n : ℕ) : ℕ := Probability.dyadicSize n
  let m (n : ℕ) : ℕ := Probability.dyadicSize (2 * Q n)
  let advWord := watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc
  have hQPoly : ComputableInPolyTime Q encUnary encUnary :=
    computableInPolyTime_watersQueryBudget P.G₀ hDesc cCoins degCoins cEnc kEnc
  have hQPb : PolynomiallyBounded fun n =>
      watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length := by
    obtain ⟨cQ, dQ, hQle⟩ := hQPoly.polyBounded_length.exists_le
    exact polynomiallyBounded_iff_le.mpr ⟨cQ, dQ, fun n => by simpa using hQle n⟩
  have hKmPoly : PolynomiallyBounded fun n => K n * m n := by fun_prop
  have hOrd := eventually_lt_order_of_cdh P.G₀ hCDH hKmPoly
  have hcdhNeg : Negligible fun n => Game.succProbability
      (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) :=
    (P.toDecodableG₀.cdh_iff_encoded _).mp hCDH advWord
      (isPPTOn_watersCDHWordAdversary P hDesc machine cCoins degCoins cEnc kEnc)
  negligible eventually (hOrd.mono fun n hn =>
    succProbability_eufCmaGame_waters_le P hSym description hDesc adversary machine
      cCoins degCoins cEnc kEnc n hlen hrunCoins hn)

/-- **Corollary under `CoCDH` for the fixed-length `watersSignatureScheme`**:
`SignatureScheme.EUFCMA` holds under `P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n))` alone
(with no random oracle or auxiliary hardness assumptions), deduced from
`CDH.eufCma_watersSignatureScheme` (unregistered CDH step following Waters, EUROCRYPT 2005, §7.1
and §7.2, Theorem 2 + following paragraph, p. 125). -/
theorem CoCDH.eufCma_watersSignatureScheme (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n)) :
    (watersSignatureScheme P hSym description hDesc).EUFCMA :=
  CDH.eufCma_watersSignatureScheme P hSym description hDesc hCoCDH.cdh

/-- **Standard-model EUF-CMA security on arbitrary-length messages** (Waters, EUROCRYPT 2005,
§7.1; [KatzLindell2020], Theorem 13.4, p. 468): unlike the fixed-length `watersSignatureScheme`,
arbitrary-length `WordSignatureScheme.EUFCMA` for `watersWordScheme` requires **both**
`hCDH : P.G₀.CDH fun n => PMF.pure (description n)` and a polynomial-time length-preserving
collision-resistant `hH : HashFamily H` (via `SignatureScheme.EUFCMA.wordEUFCMA_of_hashFamily` and
`HashAndSign.scheme`). -/
theorem CDH.eufCma_watersWordScheme (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (hCDH : P.G₀.CDH fun n => PMF.pure (description n))
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    (watersWordScheme P hSym description hDesc H hH.polyTime hH.length_eq).EUFCMA :=
  (CDH.eufCma_watersSignatureScheme P hSym description hDesc hCDH).wordEUFCMA_of_hashFamily hH

end Cslib.Crypto.Waters
