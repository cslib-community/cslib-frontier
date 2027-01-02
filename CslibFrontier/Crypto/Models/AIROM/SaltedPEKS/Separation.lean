/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Bounds
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Unsalted PEKS Preprocessing Break and Salted-vs-Unsalted Separation

Constructs a zero-random-oracle-query (`T = 0`) preprocessing adversary against unsalted
(`Salt = Unit`) BDOP04 PEKS using `|G1| * 2 ^ |Gt| <= 2 ^ S` advice bits via
`Cslib.BitString.fintypeEncodingOfCardLe` to store `(H1((), w0), fun t => H2((), t) 0)`.

Because `pair` is `F`-bilinear, any preimage `r' * g = u` recovers `r' * pair h0 pk = r * pair h0
pk` with no injectivity assumption on `k |-> k * g`. The adversary achieves:

* Exact `IND$-CKA` advantage `1 / 2` for every trapdoor budget `q : Nat`.
* Exact left-vs-right `IND-CKA` advantage `(1 - 1 / |G1|) / 2` for distinct challenge keywords
  `w0 != w1` whenever `x |-> pair x g` is injective.

Combined with the unconditional `T = 0` salted `AI-ROM` bounds
(`airom_saltedPEKSRealIdeal_zero_queries_le`, `airom_saltedPEKSLR_zero_queries_le`), this yields
the concrete separation witness `salted_vs_unsalted_peks_separation` on `ZMod 3`, `W = Bool`,
`Tag = BitString 1`, `S = 5`, `q = 1`, `T = 0`: exact advantages `1 / 2` and `1 / 3` unsalted
(`Salt = Unit`) versus `< 1 / 4` for every `0`-RO-query adversary when `Salt = BitString 16`.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-! ### Unsalted Preprocessing Table Adversary -/

section TableBreak

variable {F G₁ Gₜ W Req : Type}
  [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ]

private noncomputable def tableEncoding [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ] {S : ℕ}
    (hS : Fintype.card G₁ * 2 ^ Fintype.card Gₜ ≤ 2 ^ S) :
    (G₁ × (Gₜ → Bool)) ↪ BitString S :=
  Cslib.BitString.fintypeEncodingOfCardLe (G₁ × (Gₜ → Bool))
    (by simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool] using hS)

private noncomputable def decodeTable [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ] {S : ℕ}
    (hS : Fintype.card G₁ * 2 ^ Fintype.card Gₜ ≤ 2 ^ S) (σ : BitString S) :
    G₁ × (Gₜ → Bool) :=
  open scoped Classical in
  if h : ∃ p, tableEncoding hS p = σ then h.choose else (0, fun _ => false)

omit [Field F] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem decodeTable_encode [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ] {S : ℕ}
    (hS : Fintype.card G₁ * 2 ^ Fintype.card Gₜ ≤ 2 ^ S) (p : G₁ × (Gₜ → Bool)) :
    decodeTable hS (tableEncoding hS p) = p := by
  have hex : ∃ p', tableEncoding hS p' = tableEncoding hS p := ⟨p, rfl⟩
  simp only [decodeTable, dite_eq_left hex]
  exact (tableEncoding hS).injective hex.choose_spec

private noncomputable def pairingEval (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g h0 pk u : G₁) : Gₜ :=
  open scoped Classical in
  if h : ∃ r : F, r • g = u then h.choose • pair h0 pk else 0

private theorem pairingEval_smul (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g h0 : G₁) (sk r : F) :
    pairingEval pair g h0 (sk • g) (r • g) = r • pair h0 (sk • g) := by
  have hex : ∃ r' : F, r' • g = r • g := ⟨r, rfl⟩
  simp only [pairingEval, dite_eq_left hex]
  have hr' : hex.choose • g = r • g := hex.choose_spec
  calc hex.choose • pair h0 (sk • g)
      = pair h0 (hex.choose • (sk • g)) := ((pair h0).map_smul _ _).symm
    _ = pair h0 ((hex.choose * sk) • g) := by rw [← mul_smul]
    _ = pair h0 ((sk * hex.choose) • g) := by rw [mul_comm]
    _ = pair h0 (sk • (hex.choose • g)) := by rw [mul_smul]
    _ = pair h0 (sk • (r • g)) := by rw [hr']
    _ = pair h0 ((sk * r) • g) := by rw [← mul_smul]
    _ = pair h0 ((r * sk) • g) := by rw [mul_comm]
    _ = pair h0 (r • (sk • g)) := by rw [mul_smul]
    _ = r • pair h0 (sk • g) := (pair h0).map_smul _ _

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) BDOP04 PEKS storing
`(H1((), w0), fun t => H2((), t) 0)` in `S` advice bits via `fintypeEncodingOfCardLe`. -/
public noncomputable def unsaltedPEKSTableAdversary [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    {kLen S : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (w0 : W) (req : Req)
    (hS : Fintype.card G₁ * 2 ^ Fintype.card Gₜ ≤ 2 ^ S) :
    SaltedPEKSAdversary Unit G₁ Gₜ W (BitString (kLen + 1)) Req Unit S where
  preprocess H := tableEncoding hS (peksH1 H () w0, fun t => peksH2 H () t 0)
  online σ
    | (_, _, none) => pure (.challenge req ())
    | (_, pk, some ((), .inr ct)) =>
      let (h0, tbl) := decodeTable hS σ
      pure (.guess (ct.tag 0 == tbl (pairingEval pair g h0 pk ct.ephem)))
    | (_, _, some ((), .inl _)) => pure (.guess false)

/-- `unsaltedPEKSTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedPEKSTableAdversary [Fintype G₁] [Fintype Gₜ]
    [DecidableEq Gₜ] {kLen S : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (w0 : W) (req : Req)
    (hS : Fintype.card G₁ * 2 ^ Fintype.card Gₜ ≤ 2 ^ S) :
    (unsaltedPEKSTableAdversary (kLen := kLen) pair g w0 req hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedPEKSTableAdversary]
    rcases c with ⟨_, _, _ | ⟨⟨⟩, _ | _⟩⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem postLoop_guess_eval [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ] {kLen S : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (w0 : W) (req : Req)
    (hS : Fintype.card G₁ * 2 ^ Fintype.card Gₜ ≤ 2 ^ S) (q : ℕ) (sk r : F)
    (H : SaltedPEKSDomain Unit W Gₜ → SaltedPEKSOut G₁ (BitString (kLen + 1)))
    (tagStar : BitString (kLen + 1)) :
    let A := unsaltedPEKSTableAdversary (kLen := kLen) pair g w0 req hS
    (saltedPEKSPostLoop forbid () sk (sk • g) (A.online (A.preprocess H)) req q
      (some ((), .inr ⟨r • g, tagStar⟩))).run (fun d => pure (H d)) =
      pure (tagStar 0 == peksH2 H () (r • pair (peksH1 H () w0) (sk • g)) 0) := by
  intro A
  cases q <;>
    simp [saltedPEKSPostLoop, A, unsaltedPEKSTableAdversary, decodeTable_encode, pairingEval_smul,
      run_pure]

private theorem succProb_unsalted_realSel_match [Fintype F] [DecidableEq F]
    [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ] [Fintype W] [DecidableEq W] {kLen q S : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (w0 : W) (req : Req) (hsel : sel req = w0)
    (hS : Fintype.card G₁ * 2 ^ Fintype.card Gₜ ≤ 2 ^ S) :
    (Game.succProbability (airomGame (saltedPEKSRealSelExp pair g forbid sel q)
      (unsaltedPEKSTableAdversary (kLen := kLen) pair g w0 req hS)) : ℝ) = 1 := by
  let A := unsaltedPEKSTableAdversary (kLen := kLen) pair g w0 req hS
  have hrun (H : SaltedPEKSDomain Unit W Gₜ → SaltedPEKSOut G₁ (BitString (kLen + 1))) :
      ProbComp.eval ((saltedPEKSRealSelExp pair g forbid sel q
        (A.online (A.preprocess H))).run fun d => pure (H d)) true = 1 := by
    rw [saltedPEKSRealSelExp]
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    have hunit (u : Unit) : u = () := rfl
    simp_rw [hunit, PMF.bind_const]
    have hstep (sk r : Fˣ) :
        ProbComp.eval ((Prod.fst <$> saltedPEKSTrackLoop g forbid
          (peksRealChalTag pair g sel () (sk : F) (r : F)) () (sk : F) (r : F)
          (A.online (A.preprocess H)) q [] none).run fun d => pure (H d)) true = 1 := by
      rw [saltedPEKSTrackLoop]
      have hinit : A.online (A.preprocess H) ((), (sk : F) • g, none) = pure (.challenge req ()) :=
        rfl
      simp only [hinit, peksRealChalTag, run_map, run_bind, run_query, run_pure, pure_bind,
        List.all_nil, ↓reduceIte]
      rw [postLoop_guess_eval]
      simp [hsel, peksH1, peksH2, ProbComp.eval_pure]
    rw [PMF.bind_apply]
    simp_rw [PMF.bind_apply (PMF.uniformOfFintype Fˣ), hstep, mul_one, PMF.tsum_coe]
    simp only [mul_one, PMF.tsum_coe]
  rw [Game.coe_succProbability, airomGame, PMF.bind_apply]
  dsimp only [A] at hrun
  simp_rw [hrun]
  simp only [mul_one, PMF.tsum_coe, ENNReal.toReal_one]

/-- **Unsalted `IND$-CKA` Break.** Zero-RO-query preprocessing adversary achieves exact advantage
`1 / 2` for every trapdoor budget `q` whenever `|G1| * 2 ^ |Gt| <= 2 ^ S`. -/
public theorem advantage_unsaltedPEKSTableAdversary_realIdeal_eq [Fintype F] [DecidableEq F]
    [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ] [Fintype W] [DecidableEq W] {kLen q S : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (w0 : W)
    (hS : Fintype.card G₁ * 2 ^ Fintype.card Gₜ ≤ 2 ^ S) :
    let A := unsaltedPEKSTableAdversary (kLen := kLen) pair g w0 w0 hS
    (Game.advantage (saltedPEKSRealGame pair g q A)
      (saltedPEKSIdealGame (F := F) (Gₜ := Gₜ) g q A) : ℝ) = 1 / 2 := by
  intro A
  have hreal : (Game.succProbability (saltedPEKSRealGame pair g q A) : ℝ) = 1 :=
    succProb_unsalted_realSel_match pair g _ id w0 w0 rfl hS
  have hideal : (Game.succProbability (saltedPEKSIdealGame (F := F) (Gₜ := Gₜ) g q A) : ℝ) =
      1 / 2 := by
    have hrun (H : SaltedPEKSDomain Unit W Gₜ → SaltedPEKSOut G₁ (BitString (kLen + 1))) :
        ProbComp.eval ((saltedPEKSIdealExp (F := F) (Gₜ := Gₜ) g q
          (A.online (A.preprocess H))).run fun d => pure (H d)) true = 2⁻¹ := by
      rw [saltedPEKSIdealExp, saltedPEKSIdealForbidExp]
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      have hunit (u : Unit) : u = () := rfl
      simp_rw [hunit, PMF.bind_const]
      have htag (sk r : Fˣ) :
          ProbComp.eval ((Prod.fst <$> saltedPEKSTrackLoop g (fun wStar w => decide (w = wStar))
            (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Unit) (W := W)
              (Tag := BitString (kLen + 1)) (Req := W))
            () (sk : F) (r : F) (A.online (A.preprocess H)) q [] none).run fun d =>
              pure (H d)) true = 2⁻¹ := by
        rw [saltedPEKSTrackLoop]
        have hinit : A.online (A.preprocess H) ((), (sk : F) • g, none) =
            pure (.challenge w0 ()) := rfl
        simp only [hinit, peksIdealChalTag, run_map, run_bind, run_sample, run_pure, pure_bind,
          map_bind, List.all_nil, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
        let bit := peksH2 H () ((r : F) • pair (peksH1 H () w0) ((sk : F) • g)) 0
        have hpt (tagStar : BitString (kLen + 1)) :
            ((ProbComp.eval ((saltedPEKSPostLoop (fun wStar w => decide (w = wStar)) ()
              (sk : F) ((sk : F) • g) (A.online (A.preprocess H)) w0 q
              (some ((), .inr ⟨(r : F) • g, tagStar⟩))).run (fun d => pure (H d)))).bind
              fun b => ProbComp.eval (Prod.fst <$> pure (b, some w0))) =
              PMF.pure (decide (bit = tagStar 0)) := by
          rw [postLoop_guess_eval]
          simp only [ProbComp.eval_pure, PMF.pure_bind, map_pure]
          congr 1
          change (tagStar 0 == bit) = decide (bit = tagStar 0)
          cases tagStar 0 <;> cases bit <;> rfl
        have hbind_eq : ((PMF.uniformOfFintype (BitString (kLen + 1))).bind fun tagStar =>
            (ProbComp.eval ((saltedPEKSPostLoop (fun wStar w => decide (w = wStar)) ()
              (sk : F) ((sk : F) • g) (A.online (A.preprocess H)) w0 q
              (some ((), .inr ⟨(r : F) • g, tagStar⟩))).run (fun d => pure (H d)))).bind
              fun b => ProbComp.eval (Prod.fst <$> pure (b, some w0))) =
            (PMF.uniformOfFintype (BitString (kLen + 1))).bind fun tagStar =>
              PMF.pure (decide (bit = tagStar 0)) :=
          congrArg _ (funext hpt)
        refine (congrArg (fun ν : PMF Bool => ν true) hbind_eq).trans ?_
        simpa only [Fintype.card_bool, Nat.cast_ofNat] using
          Probability.PMF.eval_uniformOfFintype_pi_eq_const (ι := Fin (kLen + 1)) (α := Bool) 0 bit
      rw [PMF.bind_apply]
      simp_rw [PMF.bind_apply (PMF.uniformOfFintype Fˣ), htag, ENNReal.tsum_mul_right,
        PMF.tsum_coe, one_mul]
    rw [Game.coe_succProbability, saltedPEKSIdealGame, airomGame, PMF.bind_apply]
    simp_rw [hrun]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  rw [Game.coe_advantage, hreal, hideal]
  norm_num

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem prob_peksH2_bit_eq_of_ne [Fintype G₁] [Nonempty G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    {kLen : ℕ} (t0 t1 : Gₜ) (hne : t1 ≠ t0) :
    ((uniformOracle Gₜ (SaltedPEKSOut G₁ (BitString (kLen + 1)))).bind fun H2 =>
      PMF.pure ((H2 t1).2 0 == (H2 t0).2 0)) true = 2⁻¹ := by
  let Out := SaltedPEKSOut G₁ (BitString (kLen + 1))
  rw [uniformOracle, Probability.PMF.bind_uniformOfFintype_pi_pair hne
    (fun y1 y0 : Out => PMF.pure (y1.2 0 == y0.2 0)), PMF.bind_comm, PMF.bind_apply]
  have hinner (y0 : Out) :
      ((PMF.uniformOfFintype Out).bind fun y1 => PMF.pure (y1.2 0 == y0.2 0)) true = 2⁻¹ := by
    rw [show ((PMF.uniformOfFintype Out).bind fun y1 => PMF.pure (y1.2 0 == y0.2 0)) =
        (PMF.uniformOfFintype (BitString (kLen + 1))).bind fun t =>
          PMF.pure (decide (y0.2 0 = t 0)) by
      conv_rhs => rw [← Probability.PMF.uniformOfFintype_prod_map_snd (α := G₁), PMF.bind_map]
      exact congrArg _ (funext fun y1 =>
        congrArg PMF.pure (by cases y1.2 0 <;> cases y0.2 0 <;> rfl))]
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using
      Probability.PMF.eval_uniformOfFintype_pi_eq_const (ι := Fin (kLen + 1)) (α := Bool) 0 (y0.2 0)
  simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem prob_peksH1_collision_eq [Fintype G₁] [Nonempty G₁] [DecidableEq G₁]
    [Fintype W] [DecidableEq W] {kLen : ℕ} (w0 w1 : W) (hne : w1 ≠ w0) :
    ((uniformOracle W (SaltedPEKSOut G₁ (BitString (kLen + 1)))).bind fun H1 =>
      PMF.pure (decide ((H1 w1).1 = (H1 w0).1))) true = (Fintype.card G₁ : ℝ≥0∞)⁻¹ := by
  let Out := SaltedPEKSOut G₁ (BitString (kLen + 1))
  rw [uniformOracle, Probability.PMF.bind_uniformOfFintype_pi_pair hne
    (fun y1 y0 : Out => PMF.pure (decide (y1.1 = y0.1))), PMF.bind_comm, PMF.bind_apply]
  have hinner (y0 : Out) : ((PMF.uniformOfFintype Out).bind fun y1 =>
      PMF.pure (decide (y1.1 = y0.1))) true = (Fintype.card G₁ : ℝ≥0∞)⁻¹ := by
    rw [show ((PMF.uniformOfFintype Out).bind fun y1 => PMF.pure (decide (y1.1 = y0.1))) =
        (PMF.uniformOfFintype G₁).bind fun x => PMF.pure (decide (x = y0.1)) by
      conv_rhs =>
        rw [← Probability.PMF.uniformOfFintype_prod_map_fst (β := BitString (kLen + 1)),
          PMF.bind_map]
      rfl, PMF.bind_apply, tsum_eq_single y0.1 (fun x hx => by simp [hx])]
    simp [PMF.uniformOfFintype_apply]
  simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem uniformOracle_unit_split [Fintype G₁] [Nonempty G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype W] [DecidableEq W] {kLen : ℕ}
    (k : (SaltedPEKSDomain Unit W Gₜ → SaltedPEKSOut G₁ (BitString (kLen + 1))) → PMF Bool) :
    (uniformOracle (SaltedPEKSDomain Unit W Gₜ) (SaltedPEKSOut G₁ (BitString (kLen + 1)))).bind k =
      (uniformOracle W (SaltedPEKSOut G₁ (BitString (kLen + 1)))).bind fun H1 =>
        (uniformOracle Gₜ (SaltedPEKSOut G₁ (BitString (kLen + 1)))).bind fun H2 =>
          k fun ⟨_, q⟩ => Sum.elim H1 H2 q := by
  let Out := SaltedPEKSOut G₁ (BitString (kLen + 1))
  let e : ((W → Out) × (Gₜ → Out)) ≃ (SaltedPEKSDomain Unit W Gₜ → Out) :=
    (Equiv.sumArrowEquivProdArrow W Gₜ Out).symm.trans
      (Equiv.arrowCongr (Equiv.uniqueProd (W ⊕ Gₜ) Unit).symm (Equiv.refl Out))
  have hm := Probability.PMF.uniformOfFintype_bind_bind_equiv e fun H => PMF.pure H
  simp only [PMF.bind_pure] at hm
  rw [uniformOracle, ← hm, PMF.bind_bind]
  refine congrArg _ (funext fun H1 => ?_)
  rw [PMF.bind_bind]
  refine congrArg _ (funext fun H2 => ?_)
  rw [PMF.pure_bind]
  rfl

private theorem prob_unsalted_lr_bit_match [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype W] [DecidableEq W] {kLen : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) {g : G₁}
    (hpair : Function.Injective fun x : G₁ => pair x g)
    {w0 w1 : W} (hne : w0 ≠ w1) (sk r : Fˣ) :
    ((uniformOracle (SaltedPEKSDomain Unit W Gₜ)
        (SaltedPEKSOut G₁ (BitString (kLen + 1)))).bind fun H =>
      PMF.pure (peksH2 H () ((r : F) • pair (peksH1 H () w1) ((sk : F) • g)) 0 ==
        peksH2 H () ((r : F) • pair (peksH1 H () w0) ((sk : F) • g)) 0)) true =
      2⁻¹ + 2⁻¹ * (Fintype.card G₁ : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformOracle_unit_split, PMF.bind_apply]
  have h2 (H1 : W → SaltedPEKSOut G₁ (BitString (kLen + 1))) :
      ((uniformOracle Gₜ (SaltedPEKSOut G₁ (BitString (kLen + 1)))).bind fun H2 =>
        PMF.pure ((H2 ((r : F) • pair (H1 w1).1 ((sk : F) • g))).2 0 ==
          (H2 ((r : F) • pair (H1 w0).1 ((sk : F) • g))).2 0)) true =
      2⁻¹ + 2⁻¹ * PMF.pure (decide ((H1 w1).1 = (H1 w0).1)) true := by
    by_cases heq : (H1 w1).1 = (H1 w0).1
    · simp only [heq, beq_self_eq_true, PMF.bind_const, decide_true, PMF.pure_apply_self, mul_one]
      exact ENNReal.inv_two_add_inv_two.symm
    · have htne : (r : F) • pair (H1 w1).1 ((sk : F) • g) ≠
          (r : F) • pair (H1 w0).1 ((sk : F) • g) :=
        fun ht => heq ((pairing_smul_eq_iff hpair sk r _ _).mp ht)
      rw [prob_peksH2_bit_eq_of_ne _ _ htne]
      simp [heq]
  have hpt (H1 : W → SaltedPEKSOut G₁ (BitString (kLen + 1))) :
      (uniformOracle W (SaltedPEKSOut G₁ (BitString (kLen + 1)))) H1 *
        ((uniformOracle Gₜ (SaltedPEKSOut G₁ (BitString (kLen + 1)))).bind fun H2 =>
          PMF.pure (peksH2 (fun ⟨_, q⟩ => Sum.elim H1 H2 q) ()
            ((r : F) • pair (peksH1 (fun ⟨_, q⟩ => Sum.elim H1 H2 q) () w1) ((sk : F) • g)) 0 ==
            peksH2 (fun ⟨_, q⟩ => Sum.elim H1 H2 q) ()
            ((r : F) • pair (peksH1 (fun ⟨_, q⟩ => Sum.elim H1 H2 q) () w0) ((sk : F) • g)) 0))
          true =
      (uniformOracle W (SaltedPEKSOut G₁ (BitString (kLen + 1)))) H1 * 2⁻¹ +
        2⁻¹ * ((uniformOracle W (SaltedPEKSOut G₁ (BitString (kLen + 1)))) H1 *
          PMF.pure (decide ((H1 w1).1 = (H1 w0).1)) true) := by
    simp only [peksH1, peksH2, Sum.elim_inl, Sum.elim_inr]
    rw [h2 H1, mul_add, mul_left_comm]
  simp_rw [hpt]
  rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.tsum_mul_left, ← PMF.bind_apply,
    prob_peksH1_collision_eq w0 w1 hne.symm]

/-- **Unsalted Left-vs-Right `IND-CKA` Break.** For distinct challenge keywords `w0 != w1` and
injective `x |-> pair x g`, the zero-RO-query preprocessing adversary achieves exact advantage
`(1 - 1 / |G1|) / 2` for every trapdoor budget `q` whenever `|G1| * 2 ^ |Gt| <= 2 ^ S`. -/
public theorem advantage_unsaltedPEKSTableAdversary_lr_eq [Fintype F] [DecidableEq F]
    [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ] [Fintype W] [DecidableEq W] {kLen q S : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) {g : G₁}
    (hpair : Function.Injective fun x : G₁ => pair x g)
    {w0 w1 : W} (hne : w0 ≠ w1)
    (hS : Fintype.card G₁ * 2 ^ Fintype.card Gₜ ≤ 2 ^ S) :
    let A := unsaltedPEKSTableAdversary (kLen := kLen) pair g w0 (w0, w1) hS
    (Game.advantage (saltedPEKSLRGame pair g false q A)
      (saltedPEKSLRGame pair g true q A) : ℝ) =
      (1 - 1 / (Fintype.card G₁ : ℝ)) / 2 := by
  intro A
  have hL : (Game.succProbability (saltedPEKSLRGame pair g false q A) : ℝ) = 1 :=
    succProb_unsalted_realSel_match pair g _ Prod.fst w0 (w0, w1) rfl hS
  have hrun (H : SaltedPEKSDomain Unit W Gₜ → SaltedPEKSOut G₁ (BitString (kLen + 1))) :
      ProbComp.eval ((saltedPEKSLRExp pair g true q
        (A.online (A.preprocess H))).run fun d => pure (H d)) =
      (PMF.uniformOfFintype Fˣ).bind fun sk =>
        (PMF.uniformOfFintype Fˣ).bind fun r =>
          PMF.pure (peksH2 H () ((r : F) • pair (peksH1 H () w1) ((sk : F) • g)) 0 ==
            peksH2 H () ((r : F) • pair (peksH1 H () w0) ((sk : F) • g)) 0) := by
    rw [saltedPEKSLRExp, saltedPEKSRealSelExp]
    simp only [↓reduceIte, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    have hunit (u : Unit) : u = () := rfl
    simp_rw [hunit, PMF.bind_const]
    refine congrArg ((PMF.uniformOfFintype Fˣ).bind ·) (funext fun sk =>
      congrArg ((PMF.uniformOfFintype Fˣ).bind ·) (funext fun r => ?_))
    rw [saltedPEKSTrackLoop]
    have hinit : A.online (A.preprocess H) ((), (sk : F) • g, none) =
        pure (.challenge (w0, w1) ()) := rfl
    simp only [hinit, peksRealChalTag, run_map, run_bind, run_query, run_pure, pure_bind,
      List.all_nil, ↓reduceIte]
    rw [postLoop_guess_eval]
    simp [peksH1, peksH2, ProbComp.eval_pure]
  have hR : (Game.succProbability (saltedPEKSLRGame pair g true q A) : ℝ) =
      1 / 2 + 1 / (2 * (Fintype.card G₁ : ℝ)) := by
    rw [Game.coe_succProbability, saltedPEKSLRGame, airomGame]
    have hbind : ((uniformOracle (SaltedPEKSDomain Unit W Gₜ)
        (SaltedPEKSOut G₁ (BitString (kLen + 1)))).bind fun H =>
          ProbComp.eval ((saltedPEKSLRExp pair g true q (A.online (A.preprocess H))).run
            fun d => pure (H d))) true = 2⁻¹ + 2⁻¹ * (Fintype.card G₁ : ℝ≥0∞)⁻¹ := by
      simp_rw [hrun]
      rw [PMF.bind_comm (uniformOracle _ _)]
      have hcomm (sk : Fˣ) := PMF.bind_comm (uniformOracle (SaltedPEKSDomain Unit W Gₜ)
        (SaltedPEKSOut G₁ (BitString (kLen + 1)))) (PMF.uniformOfFintype Fˣ)
        fun H r => PMF.pure (peksH2 H () ((r : F) • pair (peksH1 H () w1) ((sk : F) • g)) 0 ==
          peksH2 H () ((r : F) • pair (peksH1 H () w0) ((sk : F) • g)) 0)
      simp_rw [hcomm]
      rw [PMF.bind_apply]
      simp_rw [PMF.bind_apply (PMF.uniformOfFintype Fˣ),
        prob_unsalted_lr_bit_match pair hpair hne, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hne_top : (2 : ℝ≥0∞)⁻¹ * (Fintype.card G₁ : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp)
        (ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero))
    rw [hbind, ENNReal.toReal_add (by simp) hne_top, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
    ring
  rw [Game.coe_advantage, hL, hR]
  have hG1 : (0 : ℝ) < (Fintype.card G₁ : ℝ) := by exact_mod_cast Fintype.card_pos (α := G₁)
  have h1 : (1 : ℝ) ≤ (Fintype.card G₁ : ℝ) := by exact_mod_cast Fintype.card_pos (α := G₁)
  have h2 : 1 / (2 * (Fintype.card G₁ : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [abs_of_nonneg (by linarith)]
  field_simp [hG1.ne']
  ring

end TableBreak

/-! ### Concrete Unsalted-vs-Salted Separation -/

/-- **Concrete Unsalted-vs-Salted PEKS Separation.** Over identical parameters
`F = G1 = Gt = ZMod 3`, `pair = mul`, `g = 1`, `W = Bool`, `Tag = BitString 1`, `S = 5`, `q = 1`,
`T = 0`, changing only `Salt = Unit` to `Salt = BitString 16` separates unsalted PEKS (exact
advantages `1 / 2` in `IND$-CKA` and `1 / 3` in left-vs-right `IND-CKA`) from salted PEKS
(`< 1 / 4` for every `0`-RO-query `5`-bit-advice adversary in both games). -/
public theorem salted_vs_unsalted_peks_separation :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let pair := LinearMap.mul (ZMod 3) (ZMod 3)
    (∃ A : SaltedPEKSAdversary Unit (ZMod 3) (ZMod 3) Bool (BitString 1) Bool Unit 5,
      A.IsQueryBounded 0 ∧
      (Game.advantage (saltedPEKSRealGame pair (1 : ZMod 3) 1 A)
        (saltedPEKSIdealGame (F := ZMod 3) (Gₜ := ZMod 3) (1 : ZMod 3) 1 A) : ℝ) = 1 / 2) ∧
    (∃ A : SaltedPEKSAdversary Unit (ZMod 3) (ZMod 3) Bool (BitString 1) (Bool × Bool) Unit 5,
      A.IsQueryBounded 0 ∧
      (Game.advantage (saltedPEKSLRGame pair (1 : ZMod 3) false 1 A)
        (saltedPEKSLRGame pair (1 : ZMod 3) true 1 A) : ℝ) = 1 / 3) ∧
    (∀ A : SaltedPEKSAdversary (BitString 16) (ZMod 3) (ZMod 3) Bool (BitString 1) Bool Unit 5,
      A.IsQueryBounded 0 →
      (Game.advantage (saltedPEKSRealGame pair (1 : ZMod 3) 1 A)
        (saltedPEKSIdealGame (F := ZMod 3) (Gₜ := ZMod 3) (1 : ZMod 3) 1 A) : ℝ) < 1 / 4) ∧
    (∀ A : SaltedPEKSAdversary (BitString 16) (ZMod 3) (ZMod 3) Bool (BitString 1)
        (Bool × Bool) Unit 5,
      A.IsQueryBounded 0 →
      (Game.advantage (saltedPEKSLRGame pair (1 : ZMod 3) false 1 A)
        (saltedPEKSLRGame pair (1 : ZMod 3) true 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro pair
  have hS : Fintype.card (ZMod 3) * 2 ^ Fintype.card (ZMod 3) ≤ 2 ^ 5 := by
    simp [ZMod.card]
  have hpair : Function.Injective (fun x : ZMod 3 => pair x (1 : ZMod 3)) := fun x y h => by
    simpa [pair] using h
  have hnum : (4096 : ℝ) / (Fintype.card (BitString 16) : ℝ) +
      2 * (1 - Real.exp (-(Real.log 2 * ((5 : ℝ) + 4) * ((1 + 2 : ℕ) : ℝ) / (4096 : ℝ)))) +
      (2 : ℝ) ^ (-(4 : ℝ)) < 1 / 4 := by
    have hsalt : (Fintype.card (BitString 16) : ℝ) = 65536 := by
      simp [BitString]
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp := Real.add_one_le_exp
      (-(Real.log 2 * ((5 : ℝ) + 4) * ((1 + 2 : ℕ) : ℝ) / (4096 : ℝ)))
    have hrpow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]; norm_num
    rw [hsalt, hrpow]
    push_cast at hexp ⊢
    nlinarith
  refine ⟨⟨unsaltedPEKSTableAdversary (kLen := 0) pair (1 : ZMod 3) false false hS,
      isQueryBounded_unsaltedPEKSTableAdversary pair 1 false false hS,
      advantage_unsaltedPEKSTableAdversary_realIdeal_eq pair 1 false hS⟩,
    ⟨unsaltedPEKSTableAdversary (kLen := 0) pair (1 : ZMod 3) false (false, true) hS,
      isQueryBounded_unsaltedPEKSTableAdversary pair 1 false (false, true) hS, ?_⟩,
    fun A hA => (airom_saltedPEKSRealIdeal_zero_queries_le pair 1 A hA (P := 4096) (by omega)
      (slack := 4) (by norm_num)).trans_lt (by simpa using hnum),
    fun A hA => (airom_saltedPEKSLR_zero_queries_le pair 1 A hA (P := 4096) (by omega)
      (slack := 4) (by norm_num)).trans_lt (by simpa using hnum)⟩
  have hlr := advantage_unsaltedPEKSTableAdversary_lr_eq (kLen := 0) (q := 1) pair hpair
    (w0 := false) (w1 := true) (by decide) hS
  simpa only [ZMod.card, Nat.cast_ofNat] using hlr.trans (by norm_num)

end Cslib.Crypto.AIROM.SaltedPEKS
