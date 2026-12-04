/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Turing.Degree
public import CslibFrontier.Computability.WordRAM.Turing.Overhead
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Tidy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# Randomized word-RAM time gives probabilistic Turing-machine time

A fixed randomized word-RAM program `p : WordRAM.Program B r` running within `steps` instructions
at word size `width` yields an explicit fair-coin multi-tape Turing machine simulator
(`Cslib.Probability.ComputesInTimeOn`, `IsPPTOn`, and `Cslib.Crypto.Game.WithinTimeUpTo`) with
explicit polynomial simulation overhead:

`O(|encIn a| + Tw a + Te a + Ts a + Tp a + (steps a + 1) * ((|words a| + ...) * (w a + 1) +`
`prec a + 1) ^ max 3 d)`.

Two simulation regimes follow from this shared machine construction:

* **Exact dyadic fair-coin simulation (`prec = 0`).** Whenever every `ProbComp.unifFin n` range
  executed along `runRand` satisfies `IsDyadicBound n` (`∃ k, n + 1 = 2 ^ k`, e.g. `rand(0)` and
  `rand(2 ^ k - 1)`), the fair-coin Turing simulator reproduces the exact output distribution of
  `WordRAM.runRand` with zero statistical error and `Tp = Sp = 0`.
* **General `unifFin` approximate fair-coin simulation.** For arbitrary `ProbComp.unifFin n`
  ranges, modular sampling at precision `prec a` incurs statistical distance at most
  `R a / 2 ^ prec a` across `R a` executed `rand` calls (`RandCallsBounded`), transferring concrete
  `Game.WithinTimeUpTo` bounds and asymptotic `Game.Indistinguishable` security with an extra
  negligible `2 * R n / 2 ^ n` error when `prec n = n`.

## Main results

* `Cslib.WordRAM.runRandSim_computesInTimeOn_of_hasDegree`: general `ComputesInTimeOn` simulation
  of `runRandSim` along any linear-degree `FiniteRandCfg` projection.
* `Cslib.WordRAM.computesInTimeOn_of_dyadic_of_hasDegree`,
  `Cslib.WordRAM.computesInTimeOn_of_dyadic_additive`,
  `Cslib.WordRAM.computesInTimeOn_of_dyadic_bits`: exact dyadic `ComputesInTimeOn` simulations,
  including `Basis.additive` (exponent `3`) and bit-list inputs with logarithmic word size.
* `Cslib.WordRAM.isPPTOn_of_dyadic_of_polyTime`,
  `Cslib.WordRAM.withinTimeUpTo_of_dyadic`, `Cslib.WordRAM.withinTime_of_dyadic`: uniform strict
  PPT and concrete `Game.WithinTime` realizations in the exact dyadic regime.
* `Cslib.WordRAM.exists_sim_computesInTimeOn_and_closeTo_of_hasDegree`,
  `Cslib.WordRAM.exists_sim_isPPTOn_and_closeTo_of_polyTime`,
  `Cslib.WordRAM.exists_sim_withinTimeUpTo_and_advantage_le`,
  `Cslib.WordRAM.negligible_game_advantage_of_withinTime_approx`: approximate `ComputesInTimeOn`,
  `IsPPTOn`, `Game.WithinTimeUpTo`, and asymptotic `Game.Indistinguishable` transfers for
  general `unifFin`.

## References

* [S. A. Cook and R. A. Reckhow, *Time bounded random access machines*][CookReckhow1973]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.11.
-/

public section

namespace Cslib.WordRAM

open Turing.MultiTapeTM Turing.MultiTapePTM Cslib.GenericRAM Cslib.Probability
open scoped ENNReal NNReal

section Helpers

/-- Lift a closed tidy probabilistic machine to `Cslib.Probability.ComputesInTimeOn`. -/
private theorem computesInTimeOn_of_computesTidily {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {t : α → ℕ} {program : α → ProbComp β}
    {k : ℕ} {Control : Type} [Finite Control] (M : Turing.MultiTapePTM k Bool Control)
    (h : ∀ a, M.ComputesTidily (input a) (t a) (ProbOracleComp.sample (output <$> program a))) :
    ComputesInTimeOn input output t program := by
  refine ⟨k, Control, inferInstance, M, fun a => ⟨?_, ?_⟩⟩
  · have hlaw := congrArg (PMF.map Prod.fst) ((h a).runOracle (fun q => q.1.elim) ())
    rw [Turing.MultiTapePTM.runOracle_eq_sample_runClosed, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_sample, PMF.map_comp, PMF.map_comp] at hlaw
    have hid : (Prod.fst ∘ fun x : List Bool => (x, ())) = id := rfl
    rw [hid, PMF.map_id, PMF.map_id, ProbComp.eval_map] at hlaw
    exact hlaw.symm
  · exact M.runsWords_closed_halted (h a []) (M.initialConfig (input a))
      (Turing.Cfg.init_eq_wordsCfg M.initial (input a))

private theorem id_degree {α : Type} (e : α ↪ List Bool) : ComputableInDegree id e e 1 1 :=
  (Turing.MultiTapeTM.ComputableInO.id' (encMid := e)).computableInDegree
    ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl

section Projections

variable {B : Basis} {r : ℕ}

/-- Linear-degree extraction of `FiniteRandCfg.output?`. -/
theorem finiteRandCfg_output?_degree :
    ComputableInDegree (FiniteRandCfg.output? (B := B) (r := r))
      (FiniteRandCfg.encoding B r) (encSilentOption encNat) 1 1 := by
  let encFS := FiniteState.encoding (r := r) B.encoding
  have hbody : ComputableInDegree
      (fun q : FiniteRandCfg B r × (Option ℕ × FiniteState B.genericModel r) => q.2.1)
      (encProd (FiniteRandCfg.encoding B r) (encProd (encSilentOption encNat) encFS))
      (encSilentOption encNat) 1 1 :=
    ((ComputableInDegree.fst (encSilentOption encNat) encFS).comp
      (ComputableInDegree.snd (FiniteRandCfg.encoding B r) _)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hopt : ComputableInDegree
      (fun cfg : FiniteRandCfg B r => cfg.elim (none : Option ℕ) fun q => q.1)
      (FiniteRandCfg.encoding B r) (encSilentOption encNat) 1 1 :=
    ComputableInDegree.optionElim_le
      (body := fun (_ : FiniteRandCfg B r) (q : Option ℕ × FiniteState B.genericModel r) => q.1)
      (id_degree (FiniteRandCfg.encoding B r))
      (ComputableInDegree.const (encIn := FiniteRandCfg.encoding B r) (none : Option ℕ))
      hbody (by decide) (by decide)
  exact hopt.of_enc_eq fun cfg => by rcases cfg with _ | ⟨_ | v, fs⟩ <;> rfl

/-- Linear-degree extraction of `FiniteRandCfg.outputD`. -/
theorem finiteRandCfg_outputD_degree :
    ComputableInDegree (FiniteRandCfg.outputD (B := B) (r := r))
      (FiniteRandCfg.encoding B r) encNat 1 1 := by
  have hget : ComputableInDegree (fun o : Option ℕ => o.getD 0)
      (encSilentOption encNat) encNat 1 1 :=
    (ComputableInDegree.optionElim_le (body := fun (_ : Option ℕ) (v : ℕ) => v)
      (id_degree (encSilentOption encNat))
      (ComputableInDegree.const (encIn := encSilentOption encNat) (0 : ℕ))
      (ComputableInDegree.snd (encSilentOption encNat) encNat) (by decide) (by decide)).of_enc_eq
      fun o => by cases o <;> rfl
  exact (hget.comp (finiteRandCfg_output?_degree (B := B) (r := r))).mono
    (d' := 1) (e' := 1) (by decide) (by decide)

/-- Linear-degree extraction of `FiniteRandCfg.accepts`. -/
theorem finiteRandCfg_accepts_degree :
    ComputableInDegree (FiniteRandCfg.accepts (B := B) (r := r))
      (FiniteRandCfg.encoding B r) encBool 1 1 := by
  let encFS := FiniteState.encoding (r := r) B.encoding
  have hEq1 : ComputableInDegree (fun v : ℕ => decide (v = 1)) encNat encBool 1 1 :=
    (ComputableInDegree.natEq.comp
      ((id_degree encNat).prod (ComputableInDegree.const 1))).mono
      (by decide) (by decide)
  have hInner : ComputableInDegree
      (fun q : Option ℕ × FiniteState B.genericModel r => q.1.elim false (fun v => decide (v = 1)))
      (encProd (encSilentOption encNat) encFS) encBool 1 1 :=
    ComputableInDegree.optionElim_le
      (body := fun (_ : Option ℕ × FiniteState B.genericModel r) (v : ℕ) => decide (v = 1))
      (ComputableInDegree.fst (encSilentOption encNat) encFS)
      (ComputableInDegree.const false)
      (hEq1.comp (ComputableInDegree.snd _ encNat)) (by decide) (by decide)
  have hOuter : ComputableInDegree
      (fun cfg : FiniteRandCfg B r =>
        cfg.elim false (fun q => q.1.elim false (fun v => decide (v = 1))))
      (FiniteRandCfg.encoding B r) encBool 1 1 :=
    ComputableInDegree.optionElim_le
      (body := fun (_ : FiniteRandCfg B r) (q : Option ℕ × FiniteState B.genericModel r) =>
        q.1.elim false (fun v => decide (v = 1)))
      (id_degree (FiniteRandCfg.encoding B r))
      (ComputableInDegree.const false)
      (hInner.comp (ComputableInDegree.snd (FiniteRandCfg.encoding B r) _))
      (by decide) (by decide)
  exact hOuter.of_enc_eq fun cfg => by rcases cfg with _ | ⟨_ | v, fs⟩ <;> rfl

end Projections

section PrepExtract

variable {B : Basis} {r : ℕ} {α : Type} {encIn : α ↪ List Bool}

private theorem prep_inO_arith (r lenE Tw Te Ts Tp Lc Ls : ℕ) :
    Ts + (Tw + Tp + (Ls + (lenE + ((lenE + r * lenE) + (lenE + (Te + (Lc + 1) ^ 3)))))) ≤
      (r + 16) * (lenE + Tw + Te + Ts + Tp + Lc ^ 3 + Ls + 1 + 1) := by
  have hlc : Lc ^ 2 ≤ Lc ^ 3 := by
    rcases Lc with _ | n
    · simp
    · exact Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hlc1 : Lc ≤ Lc ^ 3 := by
    rcases Lc with _ | n
    · simp
    · exact Nat.le_self_pow (by decide) (n + 1)
  have hcb : (Lc + 1) ^ 3 ≤ 8 * (Lc ^ 3 + 1) := by
    calc (Lc + 1) ^ 3 = Lc ^ 3 + 3 * Lc ^ 2 + 3 * Lc + 1 := by ring
      _ ≤ 8 * (Lc ^ 3 + 1) := by omega
  have h1 : 3 * lenE + r * lenE ≤ (r + 16) * lenE := by
    have hm : (r + 16) * lenE = r * lenE + 16 * lenE := by ring
    omega
  have h2 : (Lc + 1) ^ 3 ≤ (r + 16) * (Lc ^ 3 + 1) :=
    hcb.trans (Nat.mul_le_mul_right _ (by omega))
  have h3 : Ts + Tw + Tp + Te + Ls ≤ (r + 16) * (Ts + Tw + Tp + Te + Ls) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h4 : (r + 16) * lenE + (r + 16) * (Ts + Tw + Tp + Te + Ls) + (r + 16) * (Lc ^ 3 + 1) ≤
      (r + 16) * (lenE + Tw + Te + Ts + Tp + Lc ^ 3 + Ls + 1 + 1) := by
    have hm : (r + 16) * lenE + (r + 16) * (Ts + Tw + Tp + Te + Ls) +
        (r + 16) * (Lc ^ 3 + 1) = (r + 16) * (lenE + Tw + Te + Ts + Tp + Lc ^ 3 + Ls + 1) := by
      ring
    rw [hm]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

private theorem prep_inO {words : α → List ℕ} {width steps prec Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInO prec encIn encUnary Tp Sp) :
    let prep : α → LoopState B r :=
      fun a => (steps a, ((width a, prec a), some (none, initState B r (words a))))
    Turing.MultiTapeTM.ComputableInO prep encIn (loopStateEnc B r)
      (fun a => (encIn a).length + Tw a + Te a + Ts a + Tp a +
        (encList encNat (words a)).length ^ 3 +
        (FiniteState.encoding (r := r) B.encoding (initState B r (words a))).length + 1)
      (fun a => (encIn a).length + Sw a + Se a + Ss a + Sp a +
        (encList encNat (words a)).length ^ 3 +
        (FiniteState.encoding (r := r) B.encoding (initState B r (words a))).length + 1) := by
  intro prep
  let memCert : NativeCertificate (fun a => initMemory (words a)) encIn
      (SparseMemory.encoding encNat encNat) :=
    initMemoryCertificate.comp ⟨Te, Se, hwords⟩
  let initCert : NativeCertificate (fun a => initState B r (words a)) encIn
      (FiniteState.encoding B.encoding) :=
    FiniteState.initConstCertificate B.encoding (NativeCertificate.const 0)
      (NativeCertificate.const 0) memCert
  have hcfg0 : Turing.MultiTapeTM.ComputableInO
      (fun a => (some (none, initState B r (words a)) : FiniteRandCfg B r))
      encIn (FiniteRandCfg.encoding B r)
      (fun a => (FiniteState.encoding (r := r) B.encoding (initState B r (words a))).length +
        initCert.time a)
      (fun a => (FiniteState.encoding (r := r) B.encoding (initState B r (words a))).length +
        initCert.space a) := by
    have hwrap : ComputableInDegree
        (fun fs : FiniteState B.genericModel r => (some (none, fs) : FiniteRandCfg B r))
        (FiniteState.encoding B.encoding) (FiniteRandCfg.encoding B r) 1 1 :=
      (ComputableInDegree.optionSome (enc₁ := encProd (encSilentOption encNat)
        (FiniteState.encoding (r := r) B.encoding)).comp
        ((ComputableInDegree.const (none : Option ℕ)).prod
          (id_degree (FiniteState.encoding B.encoding)))).mono
        (d' := 1) (e' := 1) (by decide) (by decide)
    exact (hwrap.inO_one.comp initCert.computes).mono 1 (fun _ => by omega) (fun _ => by omega)
  have hall := Turing.MultiTapeTM.ComputableInO.prod hsteps
    (Turing.MultiTapeTM.ComputableInO.prod
      (Turing.MultiTapeTM.ComputableInO.prod hwidth hprec) hcfg0)
  have hmono : Turing.MultiTapeTM.ComputableInO prep encIn (loopStateEnc B r) _ _ := hall
  refine hmono.mono (r + 16) (fun a => ?_) (fun a => ?_)
  · have htime : initCert.time a = (encIn a).length +
        ((FiniteState.constRegsCertificate (r := r) B.encoding (NativeCertificate.const 0)).time a +
          ((NativeCertificate.const 0).time a + memCert.time a)) := rfl
    rw [htime]
    dsimp only [memCert]
    simp only [FiniteState.constRegsCertificate, NativeCertificate.const_time,
      NativeCertificate.comp_time, initMemoryCertificate, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    exact prep_inO_arith r (encIn a).length (Tw a) (Te a) (Ts a) (Tp a)
      (encList encNat (words a)).length
      (FiniteState.encoding (r := r) B.encoding (initState B r (words a))).length
  · have hspace : initCert.space a = (encIn a).length +
        ((FiniteState.constRegsCertificate (r := r) B.encoding
          (NativeCertificate.const 0)).space a +
          ((NativeCertificate.const 0).space a + memCert.space a)) := rfl
    rw [hspace]
    dsimp only [memCert]
    simp only [FiniteState.constRegsCertificate, NativeCertificate.const_space,
      NativeCertificate.comp_space, initMemoryCertificate, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    exact prep_inO_arith r (encIn a).length (Sw a) (Se a) (Ss a) (Sp a)
      (encList encNat (words a)).length
      (FiniteState.encoding (r := r) B.encoding (initState B r (words a))).length

private theorem extract_loop_degree {γ : Type} {encOut : γ ↪ List Bool}
    {ext : FiniteRandCfg B r → γ}
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ComputableInDegree (fun s : LoopState B r => ext s.2.2) (loopStateEnc B r) encOut 1 1 :=
  (hext.comp ((ComputableInDegree.snd (encProd encUnary encUnary)
    (FiniteRandCfg.encoding B r)).comp (ComputableInDegree.snd encNat _))).mono
    (d' := 1) (e' := 1) (by decide) (by decide)

private theorem initCfg_boundedIn {B : Basis} {r : ℕ} (p : Program B r) {w : ℕ}
    {words : List ℕ} (hfits : InputFits w words) :
    FiniteRandCfg.BoundedIn w (labelBound p.toGeneric) (words.length + 1)
      (some (none, initState B r words)) :=
  ⟨wordBounded_initState hfits, Nat.zero_le _, (length_entries_initState words).le⟩

private theorem length_encInitState_le {B : Basis} {r : ℕ} (p : Program B r) {w : ℕ}
    {words : List ℕ} (hfits : InputFits w words) :
    (FiniteState.encoding (r := r) B.encoding (initState B r words)).length ≤
      randCfgBound r (labelBound p.toGeneric) w (words.length + 1) := by
  have hl : (FiniteState.encoding (r := r) B.encoding (initState B r words)).length ≤
      (FiniteRandCfg.encoding B r (some (none, initState B r words))).length := by
    change (FiniteState.encoding (r := r) B.encoding (initState B r words)).length ≤
      (true :: encProd (encSilentOption encNat) (FiniteState.encoding B.encoding)
        (none, initState B r words)).length
    rw [List.length_cons, length_encProd]
    dsimp only
    omega
  exact hl.trans (FiniteRandCfg.length_encoding_le (initCfg_boundedIn p hfits))

private theorem loopBound_le_mul {B : Basis} {r : ℕ} (p : Program B r)
    {words : List ℕ} (w steps prec : ℕ) :
    loopBound r (labelBound p.toGeneric) w prec (words.length + 1) steps ≤
      (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 45) *
        ((words.length + steps + 1) * (w + 1) + prec + 1) := by
  set X := (words.length + steps + 1) * (w + 1) + prec + 1
  set K₀ := 2 * (encNat (labelBound p.toGeneric)).length + 4 * r + 14
  have hlb := loopBound_le r (labelBound p.toGeneric) w prec (words.length + 1) steps
  have htlen : (encNat steps).length ≤ steps := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr Nat.lt_two_pow_self
  have hw1 : 1 ≤ w + 1 := by omega
  have hmul : (words.length + 1 + steps + 1) * (w + 1) ≤ 2 * X := by
    have h1 : words.length + 1 + steps + 1 ≤ 2 * (words.length + steps + 1) := by omega
    calc (words.length + 1 + steps + 1) * (w + 1)
        ≤ (2 * (words.length + steps + 1)) * (w + 1) := Nat.mul_le_mul_right _ h1
      _ = 2 * ((words.length + steps + 1) * (w + 1)) := by ring
      _ ≤ 2 * X := by dsimp only [X]; omega
  have hlin : 6 * w + 2 * prec + 2 * steps + 17 ≤ 17 * X := by
    have hws : w ≤ (words.length + steps + 1) * (w + 1) := by nlinarith
    have hst : steps ≤ (words.length + steps + 1) * (w + 1) := by nlinarith
    dsimp only [X] at *; omega
  have hm := Nat.mul_le_mul_left K₀ hmul
  dsimp only [K₀] at hm
  nlinarith

private theorem poly_prep_and_sim_bound {B : Basis} {r : ℕ} (p : Program B r)
    {words : List ℕ} {w : ℕ} (hfits : InputFits w words) (steps prec D : ℕ) (hD : 3 ≤ D) :
    let X := (words.length + steps + 1) * (w + 1) + prec + 1
    let L := loopBound r (labelBound p.toGeneric) w prec (words.length + 1) steps
    (encList encNat words).length ^ 3 +
        (FiniteState.encoding (r := r) B.encoding (initState B r words)).length + 1 ≤
      (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 54) * (steps + 1) * X ^ D ∧
      (L + w + prec + 1) ^ D ≤
        (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 47) ^ D * X ^ D := by
  intro X L
  have hXpos : 1 ≤ X := by dsimp only [X]; omega
  have henc : (encList encNat words).length ≤ 2 * X := by
    have h1 := length_encList_le_of_inputFits hfits
    have h2 : words.length * (2 * w + 1) ≤ 2 * (words.length * (w + 1)) := by nlinarith
    have h3 : words.length * (w + 1) ≤ X := by
      have : words.length ≤ words.length + steps + 1 := by omega
      calc words.length * (w + 1) ≤ (words.length + steps + 1) * (w + 1) :=
            Nat.mul_le_mul_right _ this
        _ ≤ X := by dsimp only [X]; omega
    dsimp only [X] at *; omega
  have hcube : (encList encNat words).length ^ 3 ≤ 8 * X ^ D := by
    have h1 : (encList encNat words).length ^ 3 ≤ (2 * X) ^ 3 := Nat.pow_le_pow_left henc 3
    have h2 : X ^ 3 ≤ X ^ D := Nat.pow_le_pow_right hXpos hD
    have : (2 * X) ^ 3 = 8 * X ^ 3 := by ring
    omega
  have hL : L ≤ (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 45) * X :=
    loopBound_le_mul p w steps prec
  have hinit : (FiniteState.encoding (r := r) B.encoding (initState B r words)).length ≤ L := by
    have h1 := length_encInitState_le p hfits
    have h2 : randCfgBound r (labelBound p.toGeneric) w (words.length + 1) ≤
        randCfgBound r (labelBound p.toGeneric) w (words.length + 1 + steps) := by
      have hle : words.length + 1 ≤ words.length + 1 + steps := Nat.le_add_right _ _
      dsimp only [randCfgBound, stateBound]
      have := Nat.mul_le_mul_right (6 * w + 3) hle
      omega
    exact h1.trans (h2.trans (by simp only [L, loopBound]; omega))
  have hX1 : X ≤ X ^ D := Nat.le_self_pow (by omega) X
  have hXD : 1 ≤ X ^ D := Nat.one_le_pow D X hXpos
  refine ⟨?_, ?_⟩
  · have hsum : (encList encNat words).length ^ 3 +
        (FiniteState.encoding (r := r) B.encoding (initState B r words)).length + 1 ≤
        (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 54) * X ^ D := by
      nlinarith
    exact hsum.trans (Nat.mul_le_mul_right (X ^ D) (Nat.le_mul_of_pos_right _ (Nat.succ_pos steps)))
  · have hwp : w + prec + 1 ≤ 2 * X := by
      have : w + 1 ≤ (words.length + steps + 1) * (w + 1) := by nlinarith
      dsimp only [X]; omega
    have hlin : L + w + prec + 1 ≤
        (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 47) * X := by
      nlinarith
    calc (L + w + prec + 1) ^ D
        ≤ ((4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 47) * X) ^ D :=
          Nat.pow_le_pow_left hlin D
      _ = (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 47) ^ D * X ^ D := mul_pow _ _ D

end PrepExtract

end Helpers

/-! ## Core clocked simulation of `runRandSim` -/

section Main

variable {B : Basis} {r : ℕ} {α γ : Type} {encIn : α ↪ List Bool} {encOut : γ ↪ List Bool}

private theorem runRandSim_mid_tidy
    {D : ℕ} {p : Program B r} {words : α → List ℕ} {width steps prec : α → ℕ}
    (hfits : ∀ a, InputFits (width a) (words a))
    {kp ks Cs : ℕ} {Sp' Ss' : Type}
    {tmPrep : Turing.MultiTapeTM kp Bool Sp'} {simM : Turing.MultiTapePTM ks Bool Ss'}
    {tp sp : α → ℕ}
    (hPrepTM : ∀ a, tmPrep.ComputesTidilyInTimeAndSpace (encIn a)
      (loopStateEnc B r (steps a, ((width a, prec a), some (none, initState B r (words a)))))
      (tp a) (sp a))
    (hSimM : ∀ (w prec T E : ℕ) (cfg₀ : FiniteRandCfg B r),
      FiniteRandCfg.BoundedIn w (labelBound p.toGeneric) E cfg₀ →
        simM.ComputesTidily (loopStateEnc B r (T, (w, prec), cfg₀))
          (Cs * (T + 1) * (loopBound r (labelBound p.toGeneric) w prec E T + w + prec + 1) ^ D)
          (ProbOracleComp.sample ((fun cfg => loopStateEnc B r (0, (w, prec), cfg)) <$>
            runRandSim w prec p T cfg₀)))
    (a : α) :
    let L := loopBound r (labelBound p.toGeneric) (width a) (prec a) ((words a).length + 1)
      (steps a)
    let tSim := Cs * (steps a + 1) * (L + width a + prec a + 1) ^ D
    (simM.tidyComp (ofDeterministic tmPrep) true).ComputesTidily (encIn a) (tp a + tSim + 4 * L + 9)
      (loopStateEnc B r <$> ProbOracleComp.sample
        ((fun cfg => (0, ((width a, prec a), cfg))) <$>
          runRandSim (width a) (prec a) p (steps a) (some (none, initState B r (words a))))) := by
  intro L tSim
  let prep : α → LoopState B r :=
    fun a => (steps a, ((width a, prec a), some (none, initState B r (words a))))
  have hpTidy : (ofDeterministic tmPrep).ComputesTidily (encIn a) (tp a)
      (loopStateEnc B r <$> (pure (prep a) :
        ProbOracleComp (fun _ : Empty × List Bool => List Bool) (LoopState B r))) := by
    simpa only [map_pure] using
      ComputesTidily.of_deterministic (Operation := Empty) (hPrepTM a)
  have hcomp := hpTidy.comp_encoded_of_le (encode := loopStateEnc B r) (tm₂ := simM)
    (t₂ := tSim) (l := L)
    (prog₂ := fun s : LoopState B r => ProbOracleComp.sample
      ((fun cfg => loopStateEnc B r (0, s.2.1, cfg)) <$>
        runRandSim s.2.1.1 s.2.1.2 p s.1 s.2.2)) true
    (fun _ oracle s a' s' ha' => by
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at ha'
      obtain ⟨rfl, _⟩ := ha'
      exact length_loopStateEnc_le le_rfl (initCfg_boundedIn p (hfits a)))
    (fun a' _ oracle s s' ha' => by
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at ha'
      obtain ⟨rfl, _⟩ := ha'
      exact hSimM (width a) (prec a) (steps a) ((words a).length + 1)
        (some (none, initState B r (words a))) (initCfg_boundedIn p (hfits a)))
  simpa only [pure_bind, ProbOracleComp.sample_map, Functor.map_map, Function.comp_def] using hcomp

private theorem runRandSim_full_tidy
    {D : ℕ} {p : Program B r} {words : α → List ℕ} {width steps prec : α → ℕ}
    (hfits : ∀ a, InputFits (width a) (words a))
    {ext : FiniteRandCfg B r → γ}
    {kp ks kE Cs ce : ℕ} {Sp' Ss' SE : Type}
    {tmPrep : Turing.MultiTapeTM kp Bool Sp'} {simM : Turing.MultiTapePTM ks Bool Ss'}
    {tmExt : Turing.MultiTapeTM kE Bool SE} {tp sp : α → ℕ} {tE sE : LoopState B r → ℕ}
    (hPrepTM : ∀ a, tmPrep.ComputesTidilyInTimeAndSpace (encIn a)
      (loopStateEnc B r (steps a, ((width a, prec a), some (none, initState B r (words a)))))
      (tp a) (sp a))
    (hSimM : ∀ (w prec T E : ℕ) (cfg₀ : FiniteRandCfg B r),
      FiniteRandCfg.BoundedIn w (labelBound p.toGeneric) E cfg₀ →
        simM.ComputesTidily (loopStateEnc B r (T, (w, prec), cfg₀))
          (Cs * (T + 1) * (loopBound r (labelBound p.toGeneric) w prec E T + w + prec + 1) ^ D)
          (ProbOracleComp.sample ((fun cfg => loopStateEnc B r (0, (w, prec), cfg)) <$>
            runRandSim w prec p T cfg₀)))
    (hce : ∀ a, tE a ≤ ce * ((loopStateEnc B r a).length + 1) ^ 1)
    (hExtTM : ∀ a, tmExt.ComputesTidilyInTimeAndSpace (loopStateEnc B r a) (encOut (ext a.2.2))
      (tE a) (sE a))
    (a : α) :
    let L := loopBound r (labelBound p.toGeneric) (width a) (prec a) ((words a).length + 1)
      (steps a)
    let tSim := Cs * (steps a + 1) * (L + width a + prec a + 1) ^ D
    ((ofDeterministic tmExt).tidyComp (simM.tidyComp (ofDeterministic tmPrep) true)
      true).ComputesTidily
      (encIn a) ((tp a + tSim + 4 * L + 9) + ce * (L + 1) + 4 * L + 9)
      (ProbOracleComp.sample (encOut <$> ((fun cfg => ext cfg) <$>
        runRandSim (width a) (prec a) p (steps a) (some (none, initState B r (words a)))))) := by
  intro L tSim
  have hmid := runRandSim_mid_tidy hfits hPrepTM hSimM a
  have hcomp := hmid.comp_encoded_of_le (encode := loopStateEnc B r)
    (tm₂ := ofDeterministic tmExt) (t₂ := ce * (L + 1)) (l := L)
    (prog₂ := fun s : LoopState B r => ProbOracleComp.sample (pure (encOut (ext s.2.2)))) true
    (fun _ oracle s a' s' ha' => by
      rw [ProbOracleComp.runWith_sample, PMF.mem_support_map_iff] at ha'
      obtain ⟨s1, hs1, hfeq⟩ := ha'
      obtain ⟨rfl, _⟩ := Prod.mk.inj hfeq
      rw [ProbComp.support_eval, OracleComp.mem_supportWith_map_iff] at hs1
      obtain ⟨cfg, hcfg, rfl⟩ := hs1
      have hb := runRandSim_boundedIn (initCfg_boundedIn p (hfits a)) hcfg
      exact length_loopStateEnc_le_add (Nat.zero_le _) le_rfl hb)
    (fun a' _ oracle s s' ha' => by
      rw [ProbOracleComp.runWith_sample, PMF.mem_support_map_iff] at ha'
      obtain ⟨s1, hs1, hfeq⟩ := ha'
      obtain ⟨rfl, _⟩ := Prod.mk.inj hfeq
      rw [ProbComp.support_eval, OracleComp.mem_supportWith_map_iff] at hs1
      obtain ⟨cfg, hcfg, rfl⟩ := hs1
      have hlen := length_loopStateEnc_le_add (prec := prec a) (Nat.zero_le _) le_rfl
        (runRandSim_boundedIn (initCfg_boundedIn p (hfits a)) hcfg)
      refine (ComputesTidily.of_deterministic (Operation := Empty)
        (hExtTM (0, ((width a, prec a), cfg)))).mono ?_
      exact (hce _).trans (by
        simp only [pow_one]
        exact Nat.mul_le_mul_left ce (Nat.add_le_add_right hlen 1)))
  simpa only [ProbOracleComp.sample_map, ProbOracleComp.sample_pure, bind_map_left, bind_pure_comp,
    Functor.map_map, Function.comp_def] using hcomp

private theorem runRandSim_full_tidy_computesInTimeOn
    {D : ℕ} {p : Program B r} {words : α → List ℕ} {width steps prec : α → ℕ}
    (hfits : ∀ a, InputFits (width a) (words a))
    {ext : FiniteRandCfg B r → γ}
    {kp ks kE Cs ce : ℕ} {Sp' Ss' SE : Type} [Finite Sp'] [Finite Ss'] [Finite SE]
    {tmPrep : Turing.MultiTapeTM kp Bool Sp'} {simM : Turing.MultiTapePTM ks Bool Ss'}
    {tmExt : Turing.MultiTapeTM kE Bool SE} {tp sp : α → ℕ} {tE sE : LoopState B r → ℕ}
    (hPrepTM : ∀ a, tmPrep.ComputesTidilyInTimeAndSpace (encIn a)
      (loopStateEnc B r (steps a, ((width a, prec a), some (none, initState B r (words a)))))
      (tp a) (sp a))
    (hSimM : ∀ (w prec T E : ℕ) (cfg₀ : FiniteRandCfg B r),
      FiniteRandCfg.BoundedIn w (labelBound p.toGeneric) E cfg₀ →
        simM.ComputesTidily (loopStateEnc B r (T, (w, prec), cfg₀))
          (Cs * (T + 1) * (loopBound r (labelBound p.toGeneric) w prec E T + w + prec + 1) ^ D)
          (ProbOracleComp.sample ((fun cfg => loopStateEnc B r (0, (w, prec), cfg)) <$>
            runRandSim w prec p T cfg₀)))
    (hce : ∀ a, tE a ≤ ce * ((loopStateEnc B r a).length + 1) ^ 1)
    (hExtTM : ∀ a, tmExt.ComputesTidilyInTimeAndSpace (loopStateEnc B r a) (encOut (ext a.2.2))
      (tE a) (sE a))
    {bound : α → ℕ}
    (hbound : ∀ a,
      let L := loopBound r (labelBound p.toGeneric) (width a) (prec a) ((words a).length + 1)
        (steps a)
      let tSim := Cs * (steps a + 1) * (L + width a + prec a + 1) ^ D
      tp a + tSim + 4 * L + 9 + ce * (L + 1) + 4 * L + 9 ≤ bound a) :
    ComputesInTimeOn encIn encOut bound
      (fun a => ext <$> runRandSim (width a) (prec a) p (steps a)
        (some (none, initState B r (words a)))) := by
  let fullM := (ofDeterministic tmExt).tidyComp (simM.tidyComp (ofDeterministic tmPrep) true) true
  exact computesInTimeOn_of_computesTidily fullM fun a =>
    (runRandSim_full_tidy hfits hPrepTM hSimM hce hExtTM a).mono (hbound a)

private theorem randSim_time_arith
    {A lwords linit steps w prec D L Y K₀ K₁ Cp Cs ce : ℕ}
    (hD : 3 ≤ D) (hYpos : 1 ≤ Y)
    (hB1 : lwords ^ 3 + linit + 1 ≤ K₀ * (steps + 1) * Y ^ D)
    (hB2 : (L + w + prec + 1) ^ D ≤ K₁ * Y ^ D)
    (hL0 : L ≤ K₀ * Y) :
    Cp * (A + lwords ^ 3 + linit + 1 + 1) + Cs * (steps + 1) * (L + w + prec + 1) ^ D +
        4 * L + 9 + ce * (L + 1) + 4 * L + 9 ≤
      (Cp * (K₀ + 2) + Cs * K₁ + (ce + 8) * (K₀ + 1) + 18) * (A + (steps + 1) * Y ^ D) := by
  set S := (steps + 1) * Y ^ D
  have hYD : 1 ≤ Y ^ D := Nat.one_le_pow D Y hYpos
  have hSYD : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hL : L ≤ K₀ * S :=
    hL0.trans (Nat.mul_le_mul_left K₀
      ((Nat.le_self_pow (by omega) Y).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
  have hprep : lwords ^ 3 + linit + 2 ≤ (K₀ + 1) * S := by
    have h1 : lwords ^ 3 + linit + 1 ≤ K₀ * S := hB1.trans_eq (mul_assoc _ _ _)
    nlinarith [hSYD]
  have htsimA : Cs * (steps + 1) * (L + w + prec + 1) ^ D ≤ Cs * K₁ * (A + S) := by
    calc Cs * (steps + 1) * (L + w + prec + 1) ^ D
        ≤ Cs * (steps + 1) * (K₁ * Y ^ D) := Nat.mul_le_mul_left _ hB2
      _ = Cs * K₁ * S := by ring
      _ ≤ Cs * K₁ * (A + S) := Nat.mul_le_mul_left _ (Nat.le_add_left S A)
  have htp : Cp * (A + lwords ^ 3 + linit + 1 + 1) ≤ Cp * (K₀ + 2) * (A + S) := by
    have hA : A + lwords ^ 3 + linit + 1 + 1 = A + (lwords ^ 3 + linit + 2) := by omega
    have h1 : A + (lwords ^ 3 + linit + 2) ≤ (K₀ + 2) * (A + S) := by nlinarith [hprep]
    rw [hA]
    exact (Nat.mul_le_mul_left Cp h1).trans_eq (mul_assoc Cp (K₀ + 2) (A + S)).symm
  have hrest : 4 * L + 9 + ce * (L + 1) + 4 * L + 9 ≤ ((ce + 8) * (K₀ + 1) + 18) * (A + S) := by
    have h1 : (ce + 8) * L ≤ (ce + 8) * K₀ * S :=
      (Nat.mul_le_mul_left (ce + 8) hL).trans_eq (mul_assoc (ce + 8) K₀ S).symm
    have h2 : ce + 18 ≤ (ce + 18) * S := by simpa using Nat.mul_le_mul_left (ce + 18) hSYD
    have h3 : (ce + 8) * K₀ * S + (ce + 18) * S ≤ ((ce + 8) * (K₀ + 1) + 18) * S := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right S (by simp only [Nat.mul_add, Nat.mul_one]; omega)
    have h4 : 4 * L + 9 + ce * (L + 1) + 4 * L + 9 ≤ ((ce + 8) * (K₀ + 1) + 18) * S := by
      calc 4 * L + 9 + ce * (L + 1) + 4 * L + 9
          = (ce + 8) * L + (ce + 18) := by ring
        _ ≤ (ce + 8) * K₀ * S + (ce + 18) * S := Nat.add_le_add h1 h2
        _ ≤ ((ce + 8) * (K₀ + 1) + 18) * S := h3
    exact h4.trans (Nat.mul_le_mul_left _ (Nat.le_add_left S A))
  have hsum := add_le_add (add_le_add htp htsimA) hrest
  have hlhs : Cp * (A + lwords ^ 3 + linit + 1 + 1) + Cs * (steps + 1) * (L + w + prec + 1) ^ D +
      (4 * L + 9 + ce * (L + 1) + 4 * L + 9) =
      Cp * (A + lwords ^ 3 + linit + 1 + 1) + Cs * (steps + 1) * (L + w + prec + 1) ^ D +
        4 * L + 9 + ce * (L + 1) + 4 * L + 9 := by ring
  have hfin : Cp * (K₀ + 2) * (A + S) + Cs * K₁ * (A + S) +
      ((ce + 8) * (K₀ + 1) + 18) * (A + S) =
      (Cp * (K₀ + 2) + Cs * K₁ + (ce + 8) * (K₀ + 1) + 18) * (A + S) := by ring
  rw [← hlhs]
  exact hsum.trans_eq hfin

private theorem runRandSim_computesInTimeOn_of_degree_aux
    {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    {p : Program B r}
    (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e)
    {words : α → List ℕ} {width steps prec Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInO prec encIn encUnary Tp Sp)
    (hfits : ∀ a, InputFits (width a) (words a))
    {ext : FiniteRandCfg B r → γ}
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ C : ℕ, ComputesInTimeOn encIn encOut
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + Tp a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + prec a + 1) ^ D))
      (fun a => ext <$> runRandSim (width a) (prec a) p (steps a)
        (some (none, initState B r (words a)))) := by
  obtain ⟨Cp, ⟨kp, Sp', _, tmPrep, hPrepTM⟩, _⟩ :=
    Internal.NormalForm.inO (prep_inO (B := B) (r := r) hwidth hwords hsteps hprec)
  obtain ⟨ks, Ss', _, simM, Cs, hSimM⟩ :=
    runRandSim_computesTidily (B := B) (r := r) hD he heD p hdet
  obtain ⟨tE, sE, ⟨ce, hce⟩, _, kE, SE, _, tmExt, hExtTM⟩ :=
    Internal.NormalForm.degree (extract_loop_degree (B := B) (r := r) (encOut := encOut) hext)
  let K₀ := 4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 54
  let K₁ := (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 47) ^ D
  refine ⟨Cp * (K₀ + 2) + Cs * K₁ + (ce + 8) * (K₀ + 1) + 18,
    runRandSim_full_tidy_computesInTimeOn hfits hPrepTM hSimM hce hExtTM fun a => ?_⟩
  dsimp only
  have hB := poly_prep_and_sim_bound p (hfits a) (steps a) (prec a) D hD
  have hL : loopBound r (labelBound p.toGeneric) (width a) (prec a) ((words a).length + 1)
      (steps a) ≤ K₀ * (((words a).length + steps a + 1) * (width a + 1) + prec a + 1) :=
    (loopBound_le_mul p (width a) (steps a) (prec a)).trans
      (Nat.mul_le_mul_right _ (by dsimp only [K₀]; omega))
  exact randSim_time_arith (K₀ := K₀) (K₁ := K₁) hD (by omega) hB.1 hB.2 hL

/-- **Clocked fair-coin simulation of `runRandSim` under a basis primitive degree `d`.**
Computes `ext <$> runRandSim ...` on a fair-coin multi-tape Turing machine within time
`O(|encIn a| + Tw a + Te a + Ts a + Tp a + (steps a + 1) * ((|words a| + ...) * (w a + 1) +`
`prec a + 1) ^ max 3 d)`. -/
theorem runRandSim_computesInTimeOn_of_hasDegree
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : α → List ℕ} {width steps prec Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInO prec encIn encUnary Tp Sp)
    (hfits : ∀ a, InputFits (width a) (words a))
    {ext : FiniteRandCfg B r → γ}
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ C : ℕ, ComputesInTimeOn encIn encOut
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + Tp a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + prec a + 1) ^ max 3 d))
      (fun a => ext <$> runRandSim (width a) (prec a) p (steps a)
        (some (none, initState B r (words a)))) :=
  runRandSim_computesInTimeOn_of_degree_aux (le_max_left 3 d) le_rfl (by omega)
    (detStepFinite_degree_of_hasDegree N p hN) hwidth hwords hsteps hprec hfits hext

/-- Polynomial-degree simulation of `runRandSim` whenever every checked basis operation is
polynomial-time. -/
theorem runRandSim_computesInTimeOn_of_polyTime
    (hop : ∀ op : B.Op, Turing.MultiTapeTM.ComputableInPolyTime (B.genericModel.checkedOp op)
      encWidthOperands (encSilentOption encNat))
    {p : Program B r} {words : α → List ℕ} {width steps prec Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInO prec encIn encUnary Tp Sp)
    (hfits : ∀ a, InputFits (width a) (words a))
    {ext : FiniteRandCfg B r → γ}
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ D ≥ 3, ∃ C : ℕ, ComputesInTimeOn encIn encOut
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + Tp a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + prec a + 1) ^ D))
      (fun a => ext <$> runRandSim (width a) (prec a) p (steps a)
        (some (none, initState B r (words a)))) := by
  obtain ⟨D, hD, hdet⟩ := detStepFinite_degree_of_polyTime hop p
  exact ⟨D, hD, runRandSim_computesInTimeOn_of_degree_aux hD (by omega) le_rfl hdet
    hwidth hwords hsteps hprec hfits hext⟩

end Main

/-! ## Exact dyadic fair-coin simulation -/

section Dyadic

variable {B : Basis} {r : ℕ} {α γ : Type} {encIn : α ↪ List Bool} {encOut : γ ↪ List Bool}

/-- **Exact dyadic fair-coin simulation (`ComputesInTimeOn`).** When every `unifFin n` range
executed along `runRand` satisfies `IsDyadicBound n` (`∃ k, n + 1 = 2 ^ k`), setting `prec = 0`
realizes `f <$> runRand ...` identically on a fair-coin Turing machine. -/
theorem computesInTimeOn_of_dyadic_of_hasDegree
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : α → List ℕ} {width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ C : ℕ, ComputesInTimeOn encIn encOut
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + 1) ^ max 3 d))
      (fun a => f <$> runRand (width a) p (steps a) (.running (State.init (words a)))) := by
  have hprec : Turing.MultiTapeTM.ComputableInO (fun _ : α => (0 : ℕ)) encIn encUnary
      (fun a => (encIn a).length) (fun a => (encIn a).length) :=
    (ComputableInDegree.const (encIn := encIn) (encMid := encUnary) 0).inO_one
  obtain ⟨C, hcomp⟩ := runRandSim_computesInTimeOn_of_hasDegree (p := p) hN hwidth hwords hsteps
    hprec hfits hext
  refine ⟨2 * C, (hcomp.congr fun a => ?_).mono fun a => ?_⟩
  · have h2 := eval_runRandSim_zero_eq_evalRand (B := B) (r := r) (w := width a) (T := steps a)
      (p := p) (cfg := some (none, initState B r (words a)))
      (s := State.init (words a)) (by simp [FiniteRandCfg.denote]) (hdyadic a)
    dsimp only [evalRand] at h2
    rw [ProbComp.eval_map, ProbComp.eval_map]
    have hm := congrArg (PMF.map f) h2
    rw [PMF.map_comp, show f ∘ FiniteRandCfg.denote = ext from funext hden] at hm
    exact hm
  · have hle : (encIn a).length + Tw a + Te a + Ts a + (encIn a).length +
        (steps a + 1) * (((words a).length + steps a + 1) * (width a + 1) + 0 + 1) ^ max 3 d ≤
        2 * ((encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
          (((words a).length + steps a + 1) * (width a + 1) + 1) ^ max 3 d) := by
      simp only [Nat.add_zero]
      omega
    exact (Nat.mul_le_mul_left C hle).trans_eq (by ring)

/-- Exact dyadic simulation projecting the totalized scalar output `RandCfg.outputD`. -/
theorem computesInTimeOn_outputD_of_dyadic_of_hasDegree
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : α → List ℕ} {width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a)) :
    ∃ C : ℕ, ComputesInTimeOn encIn encNat
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + 1) ^ max 3 d))
      (fun a => RandCfg.outputD <$>
        runRand (width a) p (steps a) (.running (State.init (words a)))) :=
  computesInTimeOn_of_dyadic_of_hasDegree hN hwidth hwords hsteps hfits hdyadic
    FiniteRandCfg.outputD_denote finiteRandCfg_outputD_degree

/-- Exact dyadic simulation projecting the Boolean decision `RandCfg.accepts`. -/
theorem computesInTimeOn_accepts_of_dyadic_of_hasDegree
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : α → List ℕ} {width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a)) :
    ∃ C : ℕ, ComputesInTimeOn encIn encBool
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + 1) ^ max 3 d))
      (fun a => RandCfg.accepts <$>
        runRand (width a) p (steps a) (.running (State.init (words a)))) :=
  computesInTimeOn_of_dyadic_of_hasDegree hN hwidth hwords hsteps hfits hdyadic
    FiniteRandCfg.accepts_denote finiteRandCfg_accepts_degree

/-- **Additive randomized word RAM, with exponent `3`.** -/
theorem computesInTimeOn_of_dyadic_additive
    {p : Program .additive r} {words : α → List ℕ} {width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg .additive r → γ}
    (hden : ∀ cfg : FiniteRandCfg .additive r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding .additive r) encOut 1 1) :
    ∃ C : ℕ, ComputesInTimeOn encIn encOut
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + 1) ^ 3))
      (fun a => f <$> runRand (width a) p (steps a) (.running (State.init (words a)))) :=
  computesInTimeOn_of_dyadic_of_hasDegree Basis.additive.quadraticPrimitives_hasDegree
    hwidth hwords hsteps hfits hdyadic hden hext

/-- **Bit-list input with logarithmic word size.** On a bit string `l : List Bool` fed as words
`l.map Bool.toNat` at word size `k * (Nat.size l.length + 1)` (`k ≥ 1`), both input word
conversion and word-size computation are quadratic in `|l|`, giving total step count
`O((|l| + 1)^2 + Ts l + (steps l + 1) * ((|l| + steps l + 1) * (k * (|l|.size + 1) + 1) + 1)^d')`
where `d' = max 3 d`. -/
theorem computesInTimeOn_of_dyadic_bits
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {k : ℕ} (hk : 1 ≤ k) {steps Ts Ss : List Bool → ℕ}
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encBits encNat Ts Ss)
    (hdyadic : ∀ l : List Bool, RandDyadicBounds (k * (Nat.size l.length + 1)) p
      (State.init (l.map Bool.toNat)) (steps l))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ C : ℕ, ComputesInTimeOn encBits encOut
      (fun l => C * ((l.length + 1) ^ 2 + Ts l + (steps l + 1) *
        ((l.length + steps l + 1) * (k * (Nat.size l.length + 1) + 1) + 1) ^ max 3 d))
      (fun l => f <$> runRand (k * (Nat.size l.length + 1)) p (steps l)
        (.running (State.init (l.map Bool.toNat)))) := by
  obtain ⟨C, hcomp⟩ := computesInTimeOn_of_dyadic_of_hasDegree hN
    (logWidthBound_degree k).inO bitsToNats_degree.inO hsteps
    (fun l => inputFits_map_toNat hk l) hdyadic hden hext
  refine ⟨3 * C, hcomp.mono fun l => ?_⟩
  simp only [encBits_apply, List.length_map]
  have h1 : l.length ≤ (l.length + 1) ^ 2 := by nlinarith
  calc C * (l.length + (l.length + 1) ^ 2 + (l.length + 1) ^ 2 + Ts l +
        (steps l + 1) * ((l.length + steps l + 1) * (k * (Nat.size l.length + 1) + 1) + 1) ^
          max 3 d)
      ≤ C * (3 * ((l.length + 1) ^ 2 + Ts l + (steps l + 1) *
          ((l.length + steps l + 1) * (k * (Nat.size l.length + 1) + 1) + 1) ^ max 3 d)) :=
        Nat.mul_le_mul_left C (by omega)
    _ = 3 * C * ((l.length + 1) ^ 2 + Ts l + (steps l + 1) *
          ((l.length + steps l + 1) * (k * (Nat.size l.length + 1) + 1) + 1) ^ max 3 d) := by
        ring

/-- General polynomial-time basis instantiation for exact dyadic `ComputesInTimeOn`. -/
theorem computesInTimeOn_of_dyadic_of_polyTime
    (hop : ∀ op : B.Op, Turing.MultiTapeTM.ComputableInPolyTime (B.genericModel.checkedOp op)
      encWidthOperands (encSilentOption encNat))
    {p : Program B r} {words : α → List ℕ} {width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ D ≥ 3, ∃ C : ℕ, ComputesInTimeOn encIn encOut
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + 1) ^ D))
      (fun a => f <$> runRand (width a) p (steps a) (.running (State.init (words a)))) := by
  have hprec : Turing.MultiTapeTM.ComputableInO (fun _ : α => (0 : ℕ)) encIn encUnary
      (fun a => (encIn a).length) (fun a => (encIn a).length) :=
    (ComputableInDegree.const (encIn := encIn) (encMid := encUnary) 0).inO_one
  obtain ⟨D, hD, C, hcomp⟩ :=
    runRandSim_computesInTimeOn_of_polyTime (p := p) hop hwidth hwords hsteps hprec hfits hext
  refine ⟨D, hD, 2 * C, (hcomp.congr fun a => ?_).mono fun a => ?_⟩
  · have h2 := eval_runRandSim_zero_eq_evalRand (B := B) (r := r) (w := width a) (T := steps a)
      (p := p) (cfg := some (none, initState B r (words a)))
      (s := State.init (words a)) (by simp [FiniteRandCfg.denote]) (hdyadic a)
    dsimp only [evalRand] at h2
    rw [ProbComp.eval_map, ProbComp.eval_map]
    have hm := congrArg (PMF.map f) h2
    rw [PMF.map_comp, show f ∘ FiniteRandCfg.denote = ext from funext hden] at hm
    exact hm
  · have hle : (encIn a).length + Tw a + Te a + Ts a + (encIn a).length +
        (steps a + 1) * (((words a).length + steps a + 1) * (width a + 1) + 0 + 1) ^ D ≤
        2 * ((encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
          (((words a).length + steps a + 1) * (width a + 1) + 1) ^ D) := by
      simp only [Nat.add_zero]
      omega
    exact (Nat.mul_le_mul_left C hle).trans_eq (by ring)

/-- Uniform strict `IsPPTOn` for exact dyadic randomized word-RAM programs when `width`, `words`,
`steps`, and schedule bounds `Tw`, `Te`, `Ts` are polynomially bounded in `|encIn a|`. -/
theorem isPPTOn_of_dyadic_of_polyTime
    (hop : ∀ op : B.Op, Turing.MultiTapeTM.ComputableInPolyTime (B.genericModel.checkedOp op)
      encWidthOperands (encSilentOption encNat))
    {p : Program B r} {words : α → List ℕ} {width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hTw : PolyBounded (fun a => (encIn a).length) Tw)
    (hTe : PolyBounded (fun a => (encIn a).length) Te)
    (hTs : PolyBounded (fun a => (encIn a).length) Ts)
    (hwB : PolyBounded (fun a => (encIn a).length) width)
    (hwordsB : PolyBounded (fun a => (encIn a).length) (fun a => (words a).length))
    (hsB : PolyBounded (fun a => (encIn a).length) steps)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    IsPPTOn encIn encOut
      (fun a => f <$> runRand (width a) p (steps a) (.running (State.init (words a)))) := by
  obtain ⟨D, _, C, hcomp⟩ := computesInTimeOn_of_dyadic_of_polyTime hop hwidth hwords hsteps
    hfits hdyadic hden hext
  exact hcomp.isPPTOn (by growth_poly)

/-- Exact dyadic `Game.WithinTimeUpTo` realization on `(n, aux)` with explicit monotone
simulation overhead `Bnd n aux.length`. -/
theorem withinTimeUpTo_of_dyadic
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : ℕ × List Bool → List ℕ}
    {width steps Tw Sw Te Se Ts Ss : ℕ × List Bool → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width (encProd encUnary encBits) encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words (encProd encUnary encBits)
      (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps (encProd encUnary encBits) encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1)
    (auxLen : ℕ → ℕ) (Bnd : ℕ → ℕ → ℕ) (hMono : ∀ n, Monotone (Bnd n))
    (hBnd : ∀ n (aux : List Bool),
      (encProd encUnary encBits (n, aux)).length + Tw (n, aux) + Te (n, aux) + Ts (n, aux) +
        (steps (n, aux) + 1) *
          (((words (n, aux)).length + steps (n, aux) + 1) * (width (n, aux) + 1) + 1) ^ max 3 d ≤
        Bnd n aux.length) :
    ∃ C : ℕ, ∀ n, Crypto.Game.WithinTimeUpTo encOut auxLen n (C * Bnd n (auxLen n))
      (fun n aux => f <$> runRand (width (n, aux)) p (steps (n, aux))
        (.running (State.init (words (n, aux))))) := by
  obtain ⟨C, hcomp⟩ := computesInTimeOn_of_dyadic_of_hasDegree hN hwidth hwords hsteps hfits
    hdyadic hden hext
  refine ⟨C, fun n => ⟨fun k m => C * Bnd k m,
    fun m hm => Nat.mul_le_mul_left C (hMono n hm),
    hcomp.mono fun a => Nat.mul_le_mul_left C (hBnd a.1 a.2)⟩⟩

/-- Exact dyadic `Game.WithinTime` realization on empty auxiliary input `[]`. -/
theorem withinTime_of_dyadic
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : ℕ × List Bool → List ℕ}
    {width steps Tw Sw Te Se Ts Ss : ℕ × List Bool → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width (encProd encUnary encBits) encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words (encProd encUnary encBits)
      (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps (encProd encUnary encBits) encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1)
    (Bnd : ℕ → ℕ → ℕ) (hMono : ∀ n, Monotone (Bnd n))
    (hBnd : ∀ n (aux : List Bool),
      (encProd encUnary encBits (n, aux)).length + Tw (n, aux) + Te (n, aux) + Ts (n, aux) +
        (steps (n, aux) + 1) *
          (((words (n, aux)).length + steps (n, aux) + 1) * (width (n, aux) + 1) + 1) ^ max 3 d ≤
        Bnd n aux.length) :
    ∃ C : ℕ, ∀ n, Crypto.Game.WithinTime encOut n (C * Bnd n 0)
      (fun n aux => f <$> runRand (width (n, aux)) p (steps (n, aux))
        (.running (State.init (words (n, aux))))) :=
  withinTimeUpTo_of_dyadic hN hwidth hwords hsteps hfits hdyadic hden hext (fun _ => 0) Bnd hMono
    hBnd

end Dyadic

/-! ## General approximate fair-coin simulation for arbitrary `unifFin` -/

section Approx

variable {B : Basis} {r : ℕ} {α γ : Type} {encIn : α ↪ List Bool} {encOut : γ ↪ List Bool}

private theorem closeTo_eval_runRandSim_map {p : Program B r} {w prec T R : ℕ}
    {words : List ℕ} (hcalls : RandCallsBounded w p (State.init words) T R)
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg) :
    CloseTo
      (ProbComp.eval (f <$> runRand w p T (.running (State.init words))))
      (ProbComp.eval (ext <$> runRandSim w prec p T (some (none, initState B r words))))
      ((R : ℝ≥0∞) / 2 ^ prec) := by
  have hc := (closeTo_evalRand_runRandSim (B := B) (r := r) (w := w) (prec := prec) (T := T)
    (R := R) (p := p) (cfg := some (none, initState B r words)) (s := State.init words)
    (by simp [FiniteRandCfg.denote]) hcalls).map f
  dsimp only [evalRand] at hc
  rw [PMF.map_comp] at hc
  rw [ProbComp.eval_map, ProbComp.eval_map]
  have hf : f ∘ FiniteRandCfg.denote = ext := funext hden
  rwa [hf] at hc

/-- **General `unifFin` approximate fair-coin simulation (`ComputesInTimeOn` + `CloseTo`).**
Exhibits a fair-coin Turing-computable sampler `sim` realizing `f <$> runRand ...` within
statistical distance `R a / 2 ^ prec a`, under call bound `RandCallsBounded`. -/
theorem exists_sim_computesInTimeOn_and_closeTo_of_hasDegree
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : α → List ℕ}
    {width steps prec R Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInO prec encIn encUnary Tp Sp)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hcalls : ∀ a, RandCallsBounded (width a) p (State.init (words a)) (steps a) (R a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ (sim : α → ProbComp γ) (C : ℕ),
      ComputesInTimeOn encIn encOut
        (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + Tp a + (steps a + 1) *
          (((words a).length + steps a + 1) * (width a + 1) + prec a + 1) ^ max 3 d))
        sim ∧
      ∀ a, CloseTo
        (ProbComp.eval (f <$> runRand (width a) p (steps a) (.running (State.init (words a)))))
        (ProbComp.eval (sim a)) ((R a : ℝ≥0∞) / 2 ^ prec a) := by
  let sim : α → ProbComp γ := fun a =>
    ext <$> runRandSim (width a) (prec a) p (steps a) (some (none, initState B r (words a)))
  obtain ⟨C, hcomp⟩ := runRandSim_computesInTimeOn_of_hasDegree hN hwidth hwords hsteps hprec hfits
    hext
  exact ⟨sim, C, hcomp, fun a => closeTo_eval_runRandSim_map (hcalls a) hden⟩

/-- Unconditional general `unifFin` approximate simulation using the trivial `R = steps` call
bound. -/
theorem exists_sim_computesInTimeOn_and_closeTo_steps
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : α → List ℕ}
    {width steps prec Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInO prec encIn encUnary Tp Sp)
    (hfits : ∀ a, InputFits (width a) (words a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ (sim : α → ProbComp γ) (C : ℕ),
      ComputesInTimeOn encIn encOut
        (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + Tp a + (steps a + 1) *
          (((words a).length + steps a + 1) * (width a + 1) + prec a + 1) ^ max 3 d))
        sim ∧
      ∀ a, CloseTo
        (ProbComp.eval (f <$> runRand (width a) p (steps a) (.running (State.init (words a)))))
        (ProbComp.eval (sim a)) ((steps a : ℝ≥0∞) / 2 ^ prec a) :=
  exists_sim_computesInTimeOn_and_closeTo_of_hasDegree hN hwidth hwords hsteps hprec hfits
    (fun a => runRand_isQueryBounded_steps (width a) (steps a) p (State.init (words a)))
    hden hext

/-- Additive word-RAM (`Basis.additive`, exponent `3`) approximate simulation for `unifFin`. -/
theorem exists_sim_computesInTimeOn_and_closeTo_additive
    {p : Program .additive r} {words : α → List ℕ}
    {width steps prec R Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInO prec encIn encUnary Tp Sp)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hcalls : ∀ a, RandCallsBounded (width a) p (State.init (words a)) (steps a) (R a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg .additive r → γ}
    (hden : ∀ cfg : FiniteRandCfg .additive r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding .additive r) encOut 1 1) :
    ∃ (sim : α → ProbComp γ) (C : ℕ),
      ComputesInTimeOn encIn encOut
        (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + Tp a + (steps a + 1) *
          (((words a).length + steps a + 1) * (width a + 1) + prec a + 1) ^ 3))
        sim ∧
      ∀ a, CloseTo
        (ProbComp.eval (f <$> runRand (width a) p (steps a) (.running (State.init (words a)))))
        (ProbComp.eval (sim a)) ((R a : ℝ≥0∞) / 2 ^ prec a) :=
  exists_sim_computesInTimeOn_and_closeTo_of_hasDegree Basis.additive.quadraticPrimitives_hasDegree
    hwidth hwords hsteps hprec hfits hcalls hden hext

/-- Bit-list + logarithmic word-size approximate simulation for general `unifFin`. -/
theorem exists_sim_computesInTimeOn_and_closeTo_bits
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {k : ℕ} (hk : 1 ≤ k) {steps prec R Ts Ss Tp Sp : List Bool → ℕ}
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encBits encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInO prec encBits encUnary Tp Sp)
    (hcalls : ∀ l : List Bool, RandCallsBounded (k * (Nat.size l.length + 1)) p
      (State.init (l.map Bool.toNat)) (steps l) (R l))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ (sim : List Bool → ProbComp γ) (C : ℕ),
      ComputesInTimeOn encBits encOut
        (fun l => C * ((l.length + 1) ^ 2 + Ts l + Tp l + (steps l + 1) *
          ((l.length + steps l + 1) * (k * (Nat.size l.length + 1) + 1) + prec l + 1) ^ max 3 d))
        sim ∧
      ∀ l : List Bool, CloseTo
        (ProbComp.eval (f <$> runRand (k * (Nat.size l.length + 1)) p (steps l)
          (.running (State.init (l.map Bool.toNat)))))
        (ProbComp.eval (sim l)) ((R l : ℝ≥0∞) / 2 ^ prec l) := by
  obtain ⟨sim, C, hcomp, hclose⟩ := exists_sim_computesInTimeOn_and_closeTo_of_hasDegree hN
    (logWidthBound_degree k).inO bitsToNats_degree.inO hsteps hprec
    (fun l => inputFits_map_toNat hk l) hcalls hden hext
  refine ⟨sim, 3 * C, hcomp.mono fun l => ?_, hclose⟩
  simp only [encBits_apply, List.length_map]
  have h1 : l.length ≤ (l.length + 1) ^ 2 := by nlinarith
  calc C * (l.length + (l.length + 1) ^ 2 + (l.length + 1) ^ 2 + Ts l + Tp l +
        (steps l + 1) * ((l.length + steps l + 1) * (k * (Nat.size l.length + 1) + 1) +
          prec l + 1) ^ max 3 d)
      ≤ C * (3 * ((l.length + 1) ^ 2 + Ts l + Tp l + (steps l + 1) *
          ((l.length + steps l + 1) * (k * (Nat.size l.length + 1) + 1) + prec l + 1) ^
            max 3 d)) := Nat.mul_le_mul_left C (by omega)
    _ = 3 * C * ((l.length + 1) ^ 2 + Ts l + Tp l + (steps l + 1) *
          ((l.length + steps l + 1) * (k * (Nat.size l.length + 1) + 1) + prec l + 1) ^
            max 3 d) := by ring

/-- General polynomial-time basis instantiation yielding an `IsPPTOn` approximate sampler
within `R a / 2 ^ prec a` statistical distance. -/
theorem exists_sim_isPPTOn_and_closeTo_of_polyTime
    (hop : ∀ op : B.Op, Turing.MultiTapeTM.ComputableInPolyTime (B.genericModel.checkedOp op)
      encWidthOperands (encSilentOption encNat))
    {p : Program B r} {words : α → List ℕ}
    {width steps prec R Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInO prec encIn encUnary Tp Sp)
    (hTw : PolyBounded (fun a => (encIn a).length) Tw)
    (hTe : PolyBounded (fun a => (encIn a).length) Te)
    (hTs : PolyBounded (fun a => (encIn a).length) Ts)
    (hTp : PolyBounded (fun a => (encIn a).length) Tp)
    (hwB : PolyBounded (fun a => (encIn a).length) width)
    (hwordsB : PolyBounded (fun a => (encIn a).length) (fun a => (words a).length))
    (hsB : PolyBounded (fun a => (encIn a).length) steps)
    (hpB : PolyBounded (fun a => (encIn a).length) prec)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hcalls : ∀ a, RandCallsBounded (width a) p (State.init (words a)) (steps a) (R a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ sim : α → ProbComp γ,
      IsPPTOn encIn encOut sim ∧
      ∀ a, CloseTo
        (ProbComp.eval (f <$> runRand (width a) p (steps a) (.running (State.init (words a)))))
        (ProbComp.eval (sim a)) ((R a : ℝ≥0∞) / 2 ^ prec a) := by
  let sim : α → ProbComp γ := fun a =>
    ext <$> runRandSim (width a) (prec a) p (steps a) (some (none, initState B r (words a)))
  obtain ⟨D, _, C, hcomp⟩ := runRandSim_computesInTimeOn_of_polyTime hop hwidth hwords hsteps hprec
    hfits hext
  exact ⟨sim, hcomp.isPPTOn (by growth_poly), fun a => closeTo_eval_runRandSim_map (hcalls a) hden⟩

/-- Concrete `Game.WithinTimeUpTo` + `Game.advantage` transfer for approximate `unifFin`
simulation on `(n, aux)`. -/
theorem exists_sim_withinTimeUpTo_and_advantage_le
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : ℕ × List Bool → List ℕ}
    {width steps prec R Tw Sw Te Se Ts Ss Tp Sp : ℕ × List Bool → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width (encProd encUnary encBits) encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words (encProd encUnary encBits)
      (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps (encProd encUnary encBits) encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInO prec (encProd encUnary encBits) encUnary Tp Sp)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hcalls : ∀ a, RandCallsBounded (width a) p (State.init (words a)) (steps a) (R a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1)
    (auxLen : ℕ → ℕ) (Bnd : ℕ → ℕ → ℕ) (hMono : ∀ n, Monotone (Bnd n))
    (hBnd : ∀ n (aux : List Bool),
      (encProd encUnary encBits (n, aux)).length + Tw (n, aux) + Te (n, aux) + Ts (n, aux) +
        Tp (n, aux) + (steps (n, aux) + 1) *
          (((words (n, aux)).length + steps (n, aux) + 1) * (width (n, aux) + 1) +
            prec (n, aux) + 1) ^ max 3 d ≤ Bnd n aux.length) :
    ∃ (sim : ℕ → List Bool → ProbComp γ) (C : ℕ),
      (∀ n, Crypto.Game.WithinTimeUpTo encOut auxLen n (C * Bnd n (auxLen n)) sim) ∧
      ∀ n aux (ctx : γ → Crypto.Game),
        Crypto.Game.advantage
          ((ProbComp.eval (f <$> runRand (width (n, aux)) p (steps (n, aux))
            (.running (State.init (words (n, aux)))))).bind ctx)
          ((ProbComp.eval (sim n aux)).bind ctx) ≤
          (R (n, aux) : ℝ≥0) / 2 ^ prec (n, aux) := by
  obtain ⟨sim, C, hcomp, hclose⟩ := exists_sim_computesInTimeOn_and_closeTo_of_hasDegree
    hN hwidth hwords hsteps hprec hfits hcalls hden hext
  refine ⟨fun n aux => sim (n, aux), C, fun n => ⟨fun k m => C * Bnd k m,
    fun m hm => Nat.mul_le_mul_left C (hMono n hm),
    hcomp.mono fun a => Nat.mul_le_mul_left C (hBnd a.1 a.2)⟩, fun n aux ctx => ?_⟩
  have hcl := hclose (n, aux)
  have hcast : ((R (n, aux) : ℝ≥0∞) / 2 ^ prec (n, aux)) =
      (((R (n, aux) : ℝ≥0) / 2 ^ prec (n, aux) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
      ENNReal.coe_ofNat]
  exact Crypto.Game.advantage_bind_le_of_closeTo (hcast ▸ hcl) ctx

/-- **Asymptotic game-security transfer from `Game.IndistinguishableWithin` on fair-coin
machines to arbitrary randomized word-RAM programs (including non-dyadic `unifFin`).** At
precision `prec (n, aux) = n` with polynomially bounded calls `R₀` on empty auxiliary input,
any `WithinTime`-secure pair of games `(game1, game2)` running via `ctx1 n, ctx2 n` has
negligible advantage against the word-RAM program itself. -/
theorem negligible_game_advantage_of_withinTime_approx
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {game1 game2 : (ℕ → List Bool → ProbComp γ) → ℕ → Crypto.Game}
    {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Crypto.Game.IndistinguishableWithin game1 game2 (Crypto.Game.WithinTime encOut) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Crypto.Negligible (fun n => ε n (T n)))
    (ctx1 ctx2 : ℕ → γ → Crypto.Game)
    (hg1 : ∀ adv n, game1 adv n = (ProbComp.eval (adv n [])).bind (ctx1 n))
    (hg2 : ∀ adv n, game2 adv n = (ProbComp.eval (adv n [])).bind (ctx2 n))
    {p : Program B r} {words : ℕ × List Bool → List ℕ}
    {width steps R₀ Tw Sw Te Se Ts Ss : ℕ × List Bool → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInO width (encProd encUnary encBits) encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInO words (encProd encUnary encBits)
      (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInO steps (encProd encUnary encBits) encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hcalls : ∀ n, RandCallsBounded (width (n, [])) p (State.init (words (n, [])))
      (steps (n, [])) (R₀ (n, [])))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1)
    (Bnd : ℕ → ℕ → ℕ) (hMono : ∀ n, Monotone (Bnd n))
    (hBnd : ∀ n (aux : List Bool),
      (encProd encUnary encBits (n, aux)).length + Tw (n, aux) + Te (n, aux) + Ts (n, aux) +
        (encProd encUnary encBits (n, aux)).length + (steps (n, aux) + 1) *
          (((words (n, aux)).length + steps (n, aux) + 1) * (width (n, aux) + 1) + n + 1) ^
            max 3 d ≤ Bnd n aux.length)
    (hBndPoly : PolynomiallyBounded (fun n => Bnd n 0))
    (hRPoly : PolynomiallyBounded (fun n => R₀ (n, []))) :
    let raw : ℕ → List Bool → ProbComp γ := fun n aux =>
      f <$> runRand (width (n, aux)) p (steps (n, aux)) (.running (State.init (words (n, aux))))
    Crypto.Negligible (fun n => Crypto.Game.advantage (game1 raw n) (game2 raw n)) := by
  intro raw
  have hprec : Turing.MultiTapeTM.ComputableInO (fun a : ℕ × List Bool => a.1)
      (encProd encUnary encBits) encUnary
      (fun a => (encProd encUnary encBits a).length)
      (fun a => (encProd encUnary encBits a).length) :=
    (ComputableInDegree.fst encUnary encBits).inO_one
  let R : ℕ × List Bool → ℕ := fun a =>
    if a.2 = [] then R₀ (a.1, []) else steps a
  have hcallsAll : ∀ a, RandCallsBounded (width a) p (State.init (words a)) (steps a) (R a) := by
    rintro ⟨n, aux⟩
    by_cases h : aux = []
    · subst h; simpa [R] using hcalls n
    · simpa [R, h] using runRand_isQueryBounded_steps (width (n, aux)) (steps (n, aux)) p
        (State.init (words (n, aux)))
  obtain ⟨sim, C, hWithin, hadv⟩ := exists_sim_withinTimeUpTo_and_advantage_le hN
    hwidth hwords hsteps hprec hfits hcallsAll hden hext (fun _ => 0) Bnd hMono hBnd
  have hSimNeg : Crypto.Negligible (fun n => ε n (C * Bnd n 0)) :=
    hneg (fun n => C * Bnd n 0) ((PolynomiallyBounded.const C).mul hBndPoly)
  have hLossNeg : Crypto.Negligible (fun n => 2 * (R₀ (n, []) : ℝ≥0) / 2 ^ n) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using
      ((PolynomiallyBounded.const 2).mul hRPoly).negligible_div_two_pow
  have hSum : Crypto.Negligible
      (fun n => 2 * (R₀ (n, []) : ℝ≥0) / 2 ^ n + ε n (C * Bnd n 0)) :=
    hLossNeg.add_fun hSimNeg
  refine Crypto.negligible_of_eventually_le hSum (Filter.Eventually.of_forall fun n => ?_)
  have h1 : Crypto.Game.advantage (game1 raw n) (game1 sim n) ≤ (R₀ (n, []) : ℝ≥0) / 2 ^ n := by
    rw [hg1 raw n, hg1 sim n]
    simpa [raw, R] using hadv n [] (ctx1 n)
  have h2 : Crypto.Game.advantage (game1 sim n) (game2 sim n) ≤ ε n (C * Bnd n 0) :=
    hsec n (C * Bnd n 0) sim (hWithin n)
  have h3 : Crypto.Game.advantage (game2 sim n) (game2 raw n) ≤ (R₀ (n, []) : ℝ≥0) / 2 ^ n := by
    rw [Crypto.Game.advantage_comm, hg2 raw n, hg2 sim n]
    simpa [raw, R] using hadv n [] (ctx2 n)
  have hta := Crypto.Game.advantage_triangle (game1 raw n) (game2 sim n) (game2 raw n)
  have htb := Crypto.Game.advantage_triangle (game1 raw n) (game1 sim n) (game2 sim n)
  have h2mul : 2 * ((R₀ (n, []) : ℝ≥0) / 2 ^ n) =
      (R₀ (n, []) : ℝ≥0) / 2 ^ n + (R₀ (n, []) : ℝ≥0) / 2 ^ n := by ring
  have hdiv : 2 * (R₀ (n, []) : ℝ≥0) / 2 ^ n =
      (R₀ (n, []) : ℝ≥0) / 2 ^ n + (R₀ (n, []) : ℝ≥0) / 2 ^ n := by
    rw [mul_div_assoc, h2mul]
  calc Crypto.Game.advantage (game1 raw n) (game2 raw n)
      ≤ Crypto.Game.advantage (game1 raw n) (game2 sim n) +
          Crypto.Game.advantage (game2 sim n) (game2 raw n) := hta
    _ ≤ (Crypto.Game.advantage (game1 raw n) (game1 sim n) +
          Crypto.Game.advantage (game1 sim n) (game2 sim n)) +
          Crypto.Game.advantage (game2 sim n) (game2 raw n) := add_le_add htb le_rfl
    _ ≤ ((R₀ (n, []) : ℝ≥0) / 2 ^ n + ε n (C * Bnd n 0)) +
          (R₀ (n, []) : ℝ≥0) / 2 ^ n := add_le_add (add_le_add h1 h2) h3
    _ = 2 * (R₀ (n, []) : ℝ≥0) / 2 ^ n + ε n (C * Bnd n 0) := by
          rw [hdiv]; ring

end Approx

end Cslib.WordRAM
