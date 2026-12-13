/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FourRussians.Compile
public import CslibFrontier.Computability.WordRAM.FourRussians.Lowering.FriendlyCompat
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UpdateSimp

/-!
# Mixed Op Families, Friendly Compatibility, and Mixed-Op Lowering

Defines `MixedOpFamily` (`MixedOpFamily.toBasis`) and `MixedLowering`, and proves
`LookupTableFriendly.toLookupTableCompatible` and `MixedOpFamily.exists_lowering` (plus its
width-1 specialization `MixedOpFamily.exists_lowering_widthOne` using `FullWordFriendly`),
compiling mixed compatible and friendly bit operations into bounded lookup tables over a
`StorageBackend` and width-independent compiled emitters.

## Main definitions

* `Cslib.WordRAM.FourRussians.MixedOpFamily`,
  `Cslib.WordRAM.FourRussians.MixedOpFamily.toBasis`: mixed compatible/friendly `BitOp` families.
* `Cslib.WordRAM.FourRussians.MixedLowering`: bundled table specification and emitter output of
  mixed-op lowering.

## Main results

* `Cslib.WordRAM.FourRussians.LookupTableFriendly.toLookupTableCompatible`: reduces every
  friendly bit operation to a compatible one.
* `Cslib.WordRAM.FourRussians.MixedOpFamily.exists_lowering`,
  `Cslib.WordRAM.FourRussians.MixedOpFamily.exists_lowering_widthOne`: lowers mixed op families to
  table lookups plus width-independent code.
* `Cslib.WordRAM.FourRussians.two_pow_logWidth_rpow_le`,
  `Cslib.WordRAM.FourRussians.bound_of_logWidth`: subpolynomial table-size and
  build-time bounds under `L ≤ logWidth Cw M`.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM

private def localCappedSim (B : Basis) {q : ℕ} (ops : Fin q → BitOp) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    (extendBitOps B ops (fun _ => some k₁)).Simulates
      (extendBitOps B ops (fun _ => some k₂)) where
  toFun := id
  arity_eq _ := rfl
  eval_some w f args {v} h := by
    cases f with
    | inl g => exact h
    | inr i =>
      dsimp only [extendBitOps] at args
      change (if h : Option.all (fun x => decide (args 0 ≤ x)) (some k₁) = true ∧
          args 1 < 2 ^ args 0 then
        some (ops i (args 0) ⟨args 1, h.2⟩) else none) = some v at h
      change (if h : Option.all (fun x => decide (args 0 ≤ x)) (some k₂) = true ∧
          args 1 < 2 ^ args 0 then
        some (ops i (args 0) ⟨args 1, h.2⟩) else none) = some v
      split_ifs at h with c1
      split_ifs with c2
      · exact h
      · have hk1 : args 0 ≤ k₁ := of_decide_eq_true (by simpa only [Option.all_some] using c1.1)
        exact absurd ⟨by simpa only [Option.all_some] using decide_eq_true (hk1.trans hk), c1.2⟩ c2
  readsWidth_of_map _ h := h

private theorem capBitOps_mapSimulates_capped {q r : ℕ} (ops : Fin q → BitOp) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (c : Code (extendBitOps .standard ops (fun _ => none)) r) :
    (capBitOps k₁ c).mapSimulates (localCappedSim .standard ops hk) = capBitOps k₂ c := by
  induction c with
  | skip | rand _ _ => rfl
  | op o => cases o with | alu f _ _ => cases f <;> rfl | const | copy | load | store => rfl
  | seq _ _ ih1 ih2 | branch _ _ _ ih1 ih2 =>
    simp only [capBitOps, Code.mapSimulates, Cslib.Program.Code.map, id_eq] at ih1 ih2 ⊢
    simp [ih1, ih2]
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [capBitOps, Code.mapSimulates, Cslib.Program.Code.map, id_eq] at ih ⊢
    simp [ih]

private theorem mixed_div_bound (cMax : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 1 ≤ r ∧ 2 * cMax ≤ r ∧
      ∀ N : ℕ, ((cMax + 1 : ℕ) : ℝ) * (N / r : ℕ) ≤ ε * N := by
  let r := max (2 * cMax) (max 1 ⌈((cMax + 1 : ℕ) : ℝ) / ε⌉₊)
  refine ⟨r, le_trans (le_max_left _ _) (le_max_right _ _), le_max_left _ _, fun N => ?_⟩
  have hrpos : (0 : ℝ) < r := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
  have hdiv : ((N / r : ℕ) : ℝ) ≤ (N : ℝ) / r :=
    (le_div_iff₀ hrpos).mpr (by exact_mod_cast Nat.div_mul_le_self N r)
  have hc_le : ((cMax + 1 : ℕ) : ℝ) ≤ ε * r := mul_comm (r : ℝ) ε ▸ (div_le_iff₀ hε).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)))
  exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hc_le (div_nonneg (Nat.cast_nonneg N) hrpos.le)).trans_eq
      (by field_simp))

private theorem friendly_exp_sum_bound {qC qF qTab cMax r : ℕ} {ε : ℝ}
    (sF : Fin qF → ℕ) (qFSub : Fin qF → ℕ)
    (equiv : (Fin qC ⊕ Σ j : Fin qF, Fin (qFSub j)) ≃ Fin qTab)
    (subCap : ℕ → ℕ → Fin qTab → ℕ)
    (hCapC : ∀ Lc Lf i, subCap Lc Lf (equiv (.inl i)) = Lc)
    (hCapF : ∀ Lc Lf j u, subCap Lc Lf (equiv (.inr ⟨j, u⟩)) = Lf / r + sF j)
    (hLr : ∀ N : ℕ, ((cMax + 1 : ℕ) : ℝ) * (N / r : ℕ) ≤ ε * N) :
    ∃ C : ℕ, ∀ Lc Lf,
      ((∑ t : Fin qTab, 2 ^ (subCap Lc Lf t + 1) * 2 ^ (cMax * (subCap Lc Lf t + 1)) : ℕ) : ℝ)
        ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) := by
  let C := qC * 2 ^ (cMax + 1) + ∑ j : Fin qF, qFSub j * 2 ^ ((cMax + 1) * (sF j + 1))
  refine ⟨C, fun Lc Lf => ?_⟩
  have hC : ((∑ t : Fin qTab, 2 ^ (subCap Lc Lf t + 1) *
      2 ^ (cMax * (subCap Lc Lf t + 1)) : ℕ) : ℝ) =
      (∑ _ : Fin qC, ((2 ^ (Lc + 1) * 2 ^ (cMax * (Lc + 1)) : ℕ) : ℝ)) +
        ∑ j : Fin qF, ∑ _ : Fin (qFSub j),
          ((2 ^ (Lf / r + sF j + 1) * 2 ^ (cMax * (Lf / r + sF j + 1)) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← Fintype.sum_equiv equiv (fun x => ((2 ^ (subCap Lc Lf (equiv x) + 1) *
      2 ^ (cMax * (subCap Lc Lf (equiv x) + 1)) : ℕ) : ℝ)) _ (fun _ => rfl),
      Fintype.sum_sum_type, Fintype.sum_sigma]
    push_cast
    simp [hCapC, hCapF]
  have h1 : (∑ _ : Fin qC, ((2 ^ (Lc + 1) * 2 ^ (cMax * (Lc + 1)) : ℕ) : ℝ)) =
      ((qC * 2 ^ (cMax + 1) : ℕ) : ℝ) * (2 : ℝ) ^ ((cMax + 1) * Lc) := by
    have heq : 2 ^ (Lc + 1) * 2 ^ (cMax * (Lc + 1)) = 2 ^ (cMax + 1) * 2 ^ ((cMax + 1) * Lc) := by
      rw [← pow_add, ← pow_add, show Lc + 1 + cMax * (Lc + 1) = cMax + 1 + (cMax + 1) * Lc by ring]
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) ((cMax + 1) * Lc)]
    push_cast
    ring
  have hF : (∑ j : Fin qF, ∑ _ : Fin (qFSub j),
      ((2 ^ (Lf / r + sF j + 1) * 2 ^ (cMax * (Lf / r + sF j + 1)) : ℕ) : ℝ)) ≤
      ((∑ j : Fin qF, qFSub j * 2 ^ ((cMax + 1) * (sF j + 1)) : ℕ) : ℝ) * (2 : ℝ) ^ (ε * Lf) := by
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hexp : (((Lf / r + sF j + 1) + cMax * (Lf / r + sF j + 1) : ℕ) : ℝ) ≤
        ((cMax + 1) * (sF j + 1) : ℕ) + ε * Lf := by
      rw [show (Lf / r + sF j + 1) + cMax * (Lf / r + sF j + 1) =
        (cMax + 1) * (Lf / r) + (cMax + 1) * (sF j + 1) by ring]
      have hlr := hLr Lf
      cast_linarith
    have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast] at hp
    have hsum : (∑ _ : Fin (qFSub j),
        ((2 ^ (Lf / r + sF j + 1) * 2 ^ (cMax * (Lf / r + sF j + 1)) : ℕ) : ℝ)) =
        (qFSub j : ℝ) * ((2 ^ ((Lf / r + sF j + 1) + cMax * (Lf / r + sF j + 1)) : ℕ) : ℝ) := by
      simp [← pow_add, Finset.sum_const, nsmul_eq_mul]
    exact hsum ▸ ((mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (Nat.cast_nonneg _)).trans_eq
      (by
        push_cast
        ring))
  rw [hC]
  exact ((add_le_add (h1 ▸ mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_add_right _ _ : ((qC * 2 ^ (cMax + 1) : ℕ) : ℝ) ≤ (C : ℝ))
    (by positivity)) (hF.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left _ _ :
        ((∑ j, qFSub j * 2 ^ ((cMax + 1) * (sF j + 1)) : ℕ) : ℝ) ≤ (C : ℝ))
      (by positivity))))).trans_eq (by ring)

private def mixedFriendlyCompileOp {S : StorageBackend} (E : LookupEmitter S)
    {qTab r nReg qF : ℕ} (env : Fin (4 * qTab + 1) → Fin r)
    (tableIdx : Fin qF → Fin qTab) (regMap : Fin nReg → Fin r) (scrE : Fin E.nScr → Fin r)
    {opsF : Fin qF → BitOp} {caps? : Fin qF → Option ℕ} :
    Op (extendBitOps .standard opsF caps?) nReg → Code .standard r
  | .const d v => .op (.const (regMap d) v)
  | .copy d s => .op (.copy (regMap d) (regMap s))
  | .load _ _ | .store _ _ => .skip
  | .alu (Sum.inl g) d args => .op (.alu g (regMap d) (regMap ∘ args))
  | .alu (Sum.inr u) d args =>
    let t := tableIdx u
    let lay (b : Fin 4) := env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩)
    let fr := env (Fin.natAdd (4 * qTab) 0)
    .seq (E.emit lay fr (regMap (args ⟨0, by simp [extendBitOps]⟩))
      (regMap (args ⟨1, by simp [extendBitOps]⟩)) (regMap d) scrE)
      (clearMappedCode scrE)

private theorem mixedFriendlyCompileOp_not_readsWidth {S : StorageBackend} (E : LookupEmitter S)
    {qTab r nReg qF : ℕ} (env : Fin (4 * qTab + 1) → Fin r)
    (tableIdx : Fin qF → Fin qTab) (regMap : Fin nReg → Fin r) (scrE : Fin E.nScr → Fin r)
    {opsF : Fin qF → BitOp} (o : Op (extendBitOps .standard opsF (fun _ => none)) nReg)
    (ho : ¬o.ReadsWidth) :
    ¬(mixedFriendlyCompileOp E env tableIdx regMap scrE o).ReadsWidth := by
  cases o with
  | const | copy | load | store => exact id
  | alu f _ _ =>
    cases f with
    | inl g => simpa [mixedFriendlyCompileOp, Code.ReadsWidth, Op.ReadsWidth, extendBitOps,
      Basis.ReadsWidth] using ho
    | inr u => exact not_or.mpr ⟨E.not_readsWidth _ _ _ _ _ _, clearMappedCode_not_readsWidth _⟩

private theorem scr_split_prop {r rMax E_nScr nReg : ℕ} (scr : Fin (rMax + E_nScr) → Fin r)
    (hle : nReg ≤ rMax) (hscr : Function.Injective scr) :
    Function.Injective (fun a : Fin nReg => scr ⟨a.val, by omega⟩) ∧
      Function.Injective (fun s : Fin E_nScr => scr ⟨rMax + s.val, by omega⟩) ∧
      ∀ (a : Fin nReg) (s : Fin E_nScr),
        scr ⟨a.val, by omega⟩ ≠ scr ⟨rMax + s.val, by omega⟩ :=
  ⟨fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (rMax + E_nScr) → ℕ) (hscr h)),
   fun _ _ h => Fin.ext (Nat.add_left_cancel
     (congrArg (Fin.val : Fin (rMax + E_nScr) → ℕ) (hscr h))),
   fun a _ h => absurd (congrArg (Fin.val : Fin (rMax + E_nScr) → ℕ) (hscr h))
     (Nat.ne_of_lt (a.isLt.trans_le (hle.trans (Nat.le_add_right _ _))))⟩

private theorem mixedFriendly_step_post {S : StorageBackend} (E : LookupEmitter S)
    {r nReg rMax qF : ℕ} (scr : Fin (rMax + E.nScr) → Fin r) (hle : nReg ≤ rMax)
    (srcLF srcXF : Fin nReg) {d₂ y_e y_c : Data r}
    (h2_0 : ∀ s : Fin E.nScr, d₂.regs (scr ⟨rMax + s.val, by omega⟩) = 0)
    (hscr_inj : Function.Injective scr)
    (u₀ : Fin qF) (opsF : Fin qF → BitOp) (d₀ : Fin nReg) (k₁ : ℕ) (x₁ : Fin (2 ^ k₁))
    (k₀ x₀ : ℕ) (z : Data nReg)
    (hym_e : y_e.mem = (z.extend (fun a : Fin nReg => scr ⟨a.val, by omega⟩)
      ((d₂.set (scr ⟨srcLF.val, by omega⟩) k₀).set (scr ⟨srcXF.val, by omega⟩) x₀)).mem)
    (hyd_e : y_e.regs (scr ⟨d₀.val, by omega⟩) = opsF u₀ k₁ x₁)
    (hypres_e : ∀ reg, reg ≠ scr ⟨d₀.val, by omega⟩ →
      (∀ s : Fin E.nScr, scr ⟨rMax + s.val, by omega⟩ ≠ reg) →
      y_e.regs reg = (z.extend (fun a : Fin nReg => scr ⟨a.val, by omega⟩)
        ((d₂.set (scr ⟨srcLF.val, by omega⟩) k₀).set (scr ⟨srcXF.val, by omega⟩) x₀)).regs reg)
    (hym_c : y_c.mem = y_e.mem)
    (hc_0 : ∀ s : Fin E.nScr, y_c.regs (scr ⟨rMax + s.val, by omega⟩) = 0)
    (hc_pres : ∀ reg, (∀ s : Fin E.nScr, scr ⟨rMax + s.val, by omega⟩ ≠ reg) →
      y_c.regs reg = y_e.regs reg) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let d₂' := (d₂.set (regMap srcLF) k₀).set (regMap srcXF) x₀
    y_c = (z.set d₀ (opsF u₀ k₁ x₁)).extend regMap d₂' := by
  intro regMap d₂'
  let scrE (s : Fin E.nScr) : Fin r := scr ⟨rMax + s.val, by omega⟩
  obtain ⟨hreg_inj, _, hdis_RS⟩ := scr_split_prop scr hle hscr_inj
  refine Data.ext (funext fun reg => ?_) (hym_c.trans hym_e)
  by_cases h : ∃ a, regMap a = reg
  · obtain ⟨a, rfl⟩ := h
    rw [hc_pres _ (fun s => (hdis_RS a s).symm), Data.extend_regs_of_eq hreg_inj _ _ _ _ rfl]
    rcases eq_or_ne a d₀ with rfl | had
    · simpa [Data.set] using hyd_e
    · rw [hypres_e _ (hreg_inj.ne had) (fun s => (hdis_RS a s).symm),
        Data.extend_regs_of_eq hreg_inj _ _ _ _ rfl, Data.set_regs, Function.update_of_ne had]
  · by_cases hs : ∃ s, scrE s = reg
    · obtain ⟨s, rfl⟩ := hs
      rw [hc_0 s, Data.extend_regs_of_forall_ne _ _ _ (fun a => hdis_RS a s)]
      wram_simp [d₂', scrE, fun a => (hdis_RS a s).symm, (hdis_RS srcXF s).symm,
        (hdis_RS srcLF s).symm, h2_0 s]
    · rw [hc_pres reg (fun s hs' => hs ⟨s, hs'⟩),
        hypres_e reg (fun h' => h ⟨d₀, h'.symm⟩) (fun s hs' => hs ⟨s, hs'⟩),
        Data.extend_regs_of_forall_ne z _ _ (fun a ha => h ⟨a, ha⟩),
        Data.extend_regs_of_forall_ne _ _ _ (fun a ha => h ⟨a, ha⟩)]

private theorem mixedFriendly_env_eq {S : StorageBackend} (E : LookupEmitter S)
    {qTab r w rMax nReg : ℕ} (bank : TableBank S qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (scr : Fin (rMax + E.nScr) → Fin r) (hle : nReg ≤ rMax)
    (rk rx dst : Fin r) (srcLF srcXF : Fin nReg)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (hok : bank.Ok w) {d d₂ : Data r} (henv : d.regs ∘ env = bank.env)
    (hpres12 : ∀ v', d₂.regs (env v') = d.regs (env v')) (t : Fin qTab) (z : Data nReg)
    (k₀ x₀ : ℕ) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let d₂' := (d₂.set (regMap srcLF) k₀).set (regMap srcXF) x₀
    let emb := fun u : Data nReg => u.extend regMap d₂'
    (∀ v', (emb z).regs (env v') = d.regs (env v')) ∧
      ((emb z).regs ∘ (fun b => env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩)) =
        tableLayoutWords (bank.layouts t)) ∧
      TableLayout.Ok S.toStorageOps (bank.layouts t)
        ((emb z).regs (env (Fin.natAdd (4 * qTab) 0))) := by
  intro regMap d₂' emb
  have hdenv : ∀ v', (emb z).regs (env v') = d.regs (env v') := fun v' => by
    rw [Data.extend_regs_of_forall_ne z _ _ (fun a => (hdis ⟨a.val, by omega⟩).2.2.2 _)]
    dsimp only [d₂', Data.set, regMap]
    update_simp [(hdis ⟨srcXF.val, by omega⟩).2.2.2 v', (hdis ⟨srcLF.val, by omega⟩).2.2.2 v']
    exact hpres12 v'
  refine ⟨hdenv, funext fun b => by
      rw [Function.comp_apply, hdenv, ← Function.comp_apply (f := d.regs) (g := env), henv,
        bank.env_layout], by
    rw [hdenv, ← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_end]
    exact (hok.2 t).2.1⟩

private theorem mixedFriendly_step {S : StorageBackend} (E : LookupEmitter S)
    {qTab r w rMax nReg qF capF : ℕ} (bank : TableBank S qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (tableIdx : Fin qF → Fin qTab)
    (opsF : Fin qF → BitOp) (scr : Fin (rMax + E.nScr) → Fin r) (hle : nReg ≤ rMax)
    (rk rx dst : Fin r) (srcLF srcXF : Fin nReg) (hscr_inj : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (htab_ops : ∀ u, bank.ops (tableIdx u) = opsF u) (htab_cap : ∀ u, bank.caps (tableIdx u) = capF)
    (hok : bank.Ok w) {d : Data r} (hrep : bank.Rep d.mem) (hcapw : capF + 1 < w)
    (hd : d.Bounded w) (henv : d.regs ∘ env = bank.env)
    (d₂ : Data r) (hd2 : d₂.Bounded w)
    (hpres12 : ∀ v', d₂.regs (env v') = d.regs (env v'))
    (h2_0 : ∀ s : Fin E.nScr, d₂.regs (scr ⟨rMax + s.val, by omega⟩) = 0)
    {k : ℕ} {x : Fin (2 ^ k)} (hrk : d.regs rk = k) (hrx : d.regs rx = x.val) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let scrE (s : Fin E.nScr) : Fin r := scr ⟨rMax + s.val, by omega⟩
    let d₂' := (d₂.set (regMap srcLF) k).set (regMap srcXF) x.val
    let emb := fun u : Data nReg => u.extend regMap d₂'
    ∀ u₀ d₀ args z u, z.Bounded w ∧ z.mem = d.mem →
      (Op.alu (Sum.inr u₀) d₀ args :
        Op (extendBitOps .standard opsF (fun _ => some capF)) nReg).eval w z = some u →
      ∃ y, ExecBounded w bank.tableEnd
        (mixedFriendlyCompileOp E env tableIdx regMap scrE (caps? := fun _ => some capF)
          (.alu (Sum.inr u₀) d₀ args)) (emb z) y (max 1 (E.cost + E.nScr)) ∧
        y = emb u ∧ u.Bounded w ∧ u.mem = d.mem := by
  intro regMap scrE d₂' emb u₀ d₀ args z u hz heo
  obtain ⟨hreg_inj, hscrE_inj, hdis_RS⟩ := scr_split_prop scr hle hscr_inj
  have hstep_bd : u.Bounded w := (Exec.op heo).bounded hz.1
  obtain ⟨hkl, hk2, _, rfl⟩ := extendBitOps_aluInr_some heo
  obtain ⟨hdenv, hlay_e, hfr_ok⟩ := mixedFriendly_env_eq E bank env scr hle rk rx dst srcLF srcXF
    hdis hok henv hpres12 (tableIdx u₀) z k x.val
  obtain ⟨y_e, hy_e, hym_e, hyd_e, hypres_e⟩ := E.execBounded
    (fun b => env (Fin.castAdd 1 ⟨4 * (tableIdx u₀).val + b.val, by omega⟩))
    (env (Fin.natAdd (4 * qTab) 0)) (regMap (args ⟨0, by simp [extendBitOps]⟩))
    (regMap (args ⟨1, by simp [extendBitOps]⟩)) (regMap d₀) scrE (bank.layouts (tableIdx u₀))
    (bank.caps (tableIdx u₀)) (z.regs (args ⟨0, by simp [extendBitOps]⟩))
    ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ (emb z) hscrE_inj
    (fun j => ⟨(hdis _).2.2.2 _, (hdis_RS _ j).symm, (hdis_RS _ j).symm, (hdis_RS _ j).symm,
      fun _ => (hdis _).2.2.2 _⟩)
    (Data.Bounded.extend hreg_inj hz.1 ((hd2.set (hrk ▸ hd.1 rk)).set (hrx ▸ hd.1 rx)))
    hlay_e (hok.2 (tableIdx u₀)).1 hfr_ok (hok.2 (tableIdx u₀)).2.2.1
    (htab_cap u₀ ▸ hcapw) (htab_cap u₀ ▸ hkl)
    (Data.extend_regs_of_eq hreg_inj z d₂' _ _ rfl) (Data.extend_regs_of_eq hreg_inj z d₂' _ _ rfl)
  obtain ⟨y_c, hy_c, hym_c, hc_0, hc_pres⟩ :=
    clearMappedCode_execBounded (w := w) (L := bank.tableEnd) scrE y_e
  have hyd_op : y_e.regs (scr ⟨d₀.val, by omega⟩) =
      opsF u₀ (z.regs (args ⟨0, by simp [extendBitOps]⟩))
        ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ := by
    rw [hyd_e, ← htab_ops u₀]
    simpa [emb, hz.2] using hrep (tableIdx u₀) (z.regs (args ⟨0, by simp [extendBitOps]⟩))
      ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ (htab_cap u₀ ▸ hkl)
  refine ⟨y_c, ?_, mixedFriendly_step_post E scr hle srcLF srcXF h2_0 hscr_inj u₀ opsF d₀
      (z.regs (args ⟨0, by simp [extendBitOps]⟩))
      ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ k x.val z hym_e hyd_op
      hypres_e hym_c hc_0 hc_pres, hstep_bd, hz.2⟩
  dsimp only [mixedFriendlyCompileOp]
  rw [hdenv, ← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_end] at hy_e
  exact (hy_e.seq hy_c).mono (Nat.le_max_right 1 _)

private theorem mixedFriendly_pre_eq {E_nScr r nReg rMax k : ℕ}
    (scr : Fin (rMax + E_nScr) → Fin r) (hle : nReg ≤ rMax) (hscr_inj : Function.Injective scr)
    (srcLF srcXF : Fin nReg) (hsrc_ne : srcLF ≠ srcXF) (d d₂ : Data r) (hm21 : d₂.mem = d.mem)
    (x : Fin (2 ^ k)) (h1_0 : ∀ a : Fin nReg, d₂.regs (scr ⟨a.val, by omega⟩) = 0) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let d₂' := (d₂.set (regMap srcLF) k).set (regMap srcXF) x.val
    let z₀ : Data nReg :=
      { regs := Function.update (Function.update (fun _ => 0) srcLF k) srcXF x.val, mem := d.mem }
    d₂' = z₀.extend regMap d₂' := by
  intro regMap d₂' z₀
  obtain ⟨hreg_inj, _, _⟩ := scr_split_prop scr hle hscr_inj
  refine Data.ext (funext fun reg => ?_) hm21
  by_cases h : ∃ a, regMap a = reg
  · obtain ⟨a, rfl⟩ := h
    rw [Data.extend_regs_of_eq hreg_inj _ _ _ _ rfl]
    rcases eq_or_ne a srcXF with rfl | hax
    · simp [d₂', Data.set, z₀]
    · have hax' := hreg_inj.ne hax
      rcases eq_or_ne a srcLF with rfl | hal
      · have hs' := hreg_inj.ne hsrc_ne
        dsimp only [d₂', Data.set, z₀, regMap]
        update_simp [hsrc_ne]
      · have hal' := hreg_inj.ne hal
        dsimp only [d₂', Data.set, z₀, regMap]
        update_simp
        exact h1_0 a
  · exact (Data.extend_regs_of_forall_ne z₀ d₂' reg (fun a ha => h ⟨a, ha⟩)).symm

private def mixedFriendlyBodyCode {S : StorageBackend} (E : LookupEmitter S)
    {qTab r' nReg qF : ℕ} (env : Fin (4 * qTab + 1) → Fin r') (tableIdx : Fin qF → Fin qTab)
    {opsF : Fin qF → BitOp} (regMap : Fin nReg → Fin r') (scrE : Fin E.nScr → Fin r')
    (rk rx dst : Fin r') (srcLF srcXF dstF : Fin nReg)
    (code : Code (extendBitOps .standard opsF (fun _ => none)) nReg) : Code .standard r' :=
  .seq (clearMappedCode regMap) (.seq (clearMappedCode scrE)
    (.seq (.op (.copy (regMap srcLF) rk)) (.seq (.op (.copy (regMap srcXF) rx))
      (.seq (expandCode (mixedFriendlyCompileOp E env tableIdx regMap scrE) regMap code)
        (.op (.copy dst (regMap dstF)))))))

private theorem mixedFriendly_execBounded {S : StorageBackend} (E : LookupEmitter S)
    {qTab r w rMax nReg qF capF T_run : ℕ} (bank : TableBank S qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (tableIdx : Fin qF → Fin qTab)
    (opsF : Fin qF → BitOp) (scr : Fin (rMax + E.nScr) → Fin r) (hle : nReg ≤ rMax)
    (rk rx dst : Fin r) (srcLF srcXF dstF : Fin nReg)
    (code : Code (extendBitOps .standard opsF (fun _ => none)) nReg) (hreg : IsRegOnlyCode code)
    (hsrc_ne : srcLF ≠ srcXF) (hscr_inj : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (htab_ops : ∀ u, bank.ops (tableIdx u) = opsF u) (htab_cap : ∀ u, bank.caps (tableIdx u) = capF)
    (hok : bank.Ok w) {d : Data r} (hrep : bank.Rep d.mem) (hcapw : capF + 1 < w)
    (hd : d.Bounded w) (henv : d.regs ∘ env = bank.env)
    {k : ℕ} {x : Fin (2 ^ k)} (hrk : d.regs rk = k) (hrx : d.regs rx = x.val)
    {y₀ : Data nReg} (hy₀ : ExecWithin w (capBitOps capF code)
      { regs := Function.update (Function.update (fun _ => 0) srcLF k) srcXF x.val, mem := d.mem }
      y₀ T_run) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let scrE (s : Fin E.nScr) : Fin r := scr ⟨rMax + s.val, by omega⟩
    ∃ y, ExecBounded w bank.tableEnd
        (mixedFriendlyBodyCode E env tableIdx regMap scrE rk rx dst srcLF srcXF dstF code) d y
        (nReg + E.nScr + 3 + max 1 (E.cost + E.nScr) * T_run) ∧
      y.mem = d.mem ∧ y.regs dst = y₀.regs dstF ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  intro regMap scrE
  obtain ⟨hreg_inj, _, hdis_RS⟩ := scr_split_prop scr hle hscr_inj
  obtain ⟨d₁, hd₁, hm1, h1_0, hpres1⟩ :=
    clearMappedCode_execBounded (w := w) (L := bank.tableEnd) regMap d
  obtain ⟨d₂, hd₂, hm2, h2_0, hpres2⟩ :=
    clearMappedCode_execBounded (w := w) (L := bank.tableEnd) scrE d₁
  let d₂' := (d₂.set (regMap srcLF) k).set (regMap srcXF) x.val
  have hrk2 : d₂.regs rk = k :=
    (hpres2 rk fun s => (hdis _).1).trans ((hpres1 rk fun a => (hdis _).1).trans hrk)
  have hrx2 : (d₂.set (regMap srcLF) k).regs rx = x.val := by
    rw [Data.set_regs_of_ne (hdis _).2.1.symm, hpres2 rx fun s => (hdis _).2.1,
      hpres1 rx fun a => (hdis _).2.1, hrx]
  have hcp1 : ExecBounded (B := .standard) w bank.tableEnd (.op (.copy (regMap srcLF) rk)) d₂
      (d₂.set (regMap srcLF) k) 1 := hrk2 ▸ ExecBounded.copy
  have hcp2 : ExecBounded (B := .standard) w bank.tableEnd (.op (.copy (regMap srcXF) rx))
      (d₂.set (regMap srcLF) k) d₂' 1 := by
    dsimp only [d₂']
    exact hrx2 ▸ ExecBounded.copy
  let emb : Data nReg → Data r := fun u => u.extend regMap d₂'
  have hd₂'_eq := mixedFriendly_pre_eq scr hle hscr_inj srcLF srcXF hsrc_ne d d₂ (hm2.trans hm1) x
    (fun a => (hpres2 _ (fun s => (hdis_RS a s).symm)).trans (h1_0 a))
  obtain ⟨y_b, hy_b, rfl, _, hy₀_mem⟩ := expandCode_extendBitOps_execBounded (lim := bank.tableEnd)
    (K := max 1 (E.cost + E.nScr)) regMap emb (fun z => z.Bounded w ∧ z.mem = d.mem)
    (mixedFriendlyCompileOp E env tableIdx regMap scrE (caps? := fun _ => some capF))
    (Nat.le_max_left 1 _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun z a => Data.extend_regs_of_eq hreg_inj z d₂' a (regMap a) rfl)
    (fun z a v => Data.extend_set hreg_inj z d₂' a v)
    (fun _ _ _ ho hz heo => ⟨(Exec.op heo).bounded hz.1, (isRegOnlyOp_mem_eq ho heo).trans hz.2⟩)
    (mixedFriendly_step E bank env tableIdx opsF scr hle rk rx dst srcLF srcXF hscr_inj hdis
      htab_ops htab_cap hok hrep hcapw hd henv d₂ (hd₂.bounded (hd₁.bounded hd))
      (fun v' => (hpres2 _ (fun s => (hdis _).2.2.2 v')).trans
        (hpres1 _ (fun a => (hdis _).2.2.2 v'))) h2_0 hrk hrx)
    (isRegOnlyCode_allOps ((capBitOps_isRegOnly capF code).mpr hreg))
    ⟨pairData_bounded srcLF srcXF (hrk ▸ hd.1 rk) (hrx ▸ hd.1 rx) hd.2, rfl⟩
    (ExecBounded.of_execWithin_regOnly ((capBitOps_isRegOnly capF code).mpr hreg) hy₀)
  dsimp only [emb] at hy_b
  rw [expandCode_capBitOps (cF := mixedFriendlyCompileOp E env tableIdx regMap scrE)
    (cC := fun kMax =>
      mixedFriendlyCompileOp E env tableIdx regMap scrE (caps? := fun _ => some kMax))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) regMap capF code, ← hd₂'_eq] at hy_b
  refine ⟨(emb y₀).set dst ((emb y₀).regs (regMap dstF)),
    (hd₁.seq (hd₂.seq (hcp1.seq (hcp2.seq (hy_b.seq ExecBounded.copy))))).mono (by omega), hy₀_mem,
    by simpa [Data.set, emb] using Data.extend_regs_of_eq hreg_inj y₀ d₂' dstF (regMap dstF) rfl,
    fun reg hdst hj => ?_⟩
  rw [Data.set_regs, Function.update_of_ne hdst,
    Data.extend_regs_of_forall_ne y₀ d₂' reg (fun a h => hj ⟨a.val, by omega⟩ h)]
  wram_simp [d₂', regMap, (hj ⟨srcXF.val, by omega⟩).symm, (hj ⟨srcLF.val, by omega⟩).symm,
    hpres2 reg (fun s h => hj ⟨rMax + s.val, by omega⟩ h),
    hpres1 reg (fun a h => hj ⟨a.val, by omega⟩ h)]

/-- Mixed finite family pairing `LookupTableCompatible` (`compat`) and `LookupTableFriendly`
(`friendly`) bit operations for downstream lowering (`MixedOpFamily.exists_lowering`). -/
structure MixedOpFamily where
  /-- Number of compatible operations. -/
  qCompat : ℕ
  /-- Number of friendly operations. -/
  qFriendly : ℕ
  /-- Compatible bit operations (bounded at `Lc`). -/
  compat : Fin qCompat → BitOp
  /-- Friendly bit operations (bounded at `Lf`). -/
  friendly : Fin qFriendly → BitOp
  /-- Each `compat i` is `LookupTableCompatible`. -/
  compat_ok : ∀ i, LookupTableCompatible (compat i)
  /-- Each `friendly j` is `LookupTableFriendly`. -/
  friendly_ok : ∀ j, LookupTableFriendly (friendly j)

/-- Basis extending `B` with `F`'s compatible operations (capped at `capC?`) and friendly
operations (capped at `capF?`). -/
abbrev MixedOpFamily.toBasis (F : MixedOpFamily) (B : Basis := .standard)
    (capC? capF? : Option ℕ := none) : Basis :=
  extendBitOps B (Fin.addCases F.compat F.friendly)
    (Fin.addCases (fun _ => capC?) (fun _ => capF?))

/-- Tag a single uncapped `MixedOpFamily` operation with runtime caps `(Lc, Lf)`. -/
@[expose] def capMixedOp {F : MixedOpFamily} {B : Basis} {r : ℕ} (Lc Lf : ℕ) :
    Op (F.toBasis B none none) r → Op (F.toBasis B (some Lc) (some Lf)) r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu (.inl f) d args => .alu (.inl f) d args
  | .alu (.inr i) d args => .alu (.inr i) d args
  | .load d a => .load d a
  | .store a s => .store a s

/-- Tag uncapped `MixedOpFamily` `Code` over arbitrary base basis `B` with caps `(Lc, Lf)`. -/
@[expose] def capMixedCode {F : MixedOpFamily} {B : Basis} {r : ℕ} (Lc Lf : ℕ) :
    Code (F.toBasis B none none) r → Code (F.toBasis B (some Lc) (some Lf)) r :=
  _root_.Cslib.Program.Code.map (Sum.map (capMixedOp Lc Lf) id) id

/-- Bundled lowering output for a `MixedOpFamily` over a `StorageBackend S` with target friendly
exponent growth rate `ε`, containing sub-table parameters and an inline width-independent
emitter. -/
structure MixedLowering (F : MixedOpFamily) (S : StorageBackend) (ε : ℝ) where
  /-- Uniform word-width multiplier (`max (aMax * Lf) w₀ ≤ w`). -/
  aMax : ℕ
  /-- Number of lookup sub-tables in the lowered table bank. -/
  qTab : ℕ
  /-- Uniform compatibility exponent (`2 ≤ cMax`) covering every sub-table operation. -/
  cMax : ℕ
  /-- Number of scratch registers required by `emitOp`. -/
  nScr : ℕ
  /-- Upper bound on instructions executed per lowered op. -/
  K : ℕ
  /-- Additive word-width floor (`rSplit < w₀` and `slack t < w₀`). -/
  w₀ : ℕ
  /-- Divisor splitting friendly input widths `Lf` into `Lf / rSplit + slack t`. -/
  rSplit : ℕ
  /-- Bit operation implemented by each sub-table. -/
  subOps : Fin qTab → BitOp
  /-- Whether sub-table `t` corresponds to an original `F.compat` op (`true`) or a friendly
  sub-op (`false`). -/
  isCompat : Fin qTab → Bool
  /-- Per-table additive slack `< w₀` added to `Lf / rSplit` on friendly sub-tables. -/
  slack : Fin qTab → ℕ
  /-- Sub-table input-width cap as a function of compatible cap `Lc` and friendly cap `Lf`. -/
  subCap : ℕ → ℕ → Fin qTab → ℕ
  /-- Width-independent emitter compiling any op in `F` to standard Word-RAM code. -/
  emitOp : ∀ {r : ℕ}, (env : Fin (4 * qTab + 1) → Fin r) → Fin (F.qCompat + F.qFriendly) →
    Fin r → Fin r → Fin r → (Fin nScr → Fin r) → Code .standard r
  /-- Lower bound `1 ≤ aMax`. -/
  one_le_aMax : 1 ≤ aMax
  /-- Lower bound `2 ≤ cMax`. -/
  two_le_cMax : 2 ≤ cMax
  /-- Lower bound `1 ≤ K`. -/
  one_le_K : 1 ≤ K
  /-- Lower bound `1 ≤ rSplit`. -/
  one_le_rSplit : 1 ≤ rSplit
  /-- Split divisor stays strictly below the word-width floor `w₀`. -/
  rSplit_lt_w₀ : rSplit < w₀
  /-- Every friendly sub-table additive slack stays strictly below `w₀`. -/
  slack_lt_w₀ : ∀ t, slack t < w₀
  /-- Closed form of `subCap Lc Lf t` via `isCompat t`, `rSplit`, and `slack t`. -/
  subCap_eq : ∀ Lc Lf t, subCap Lc Lf t = if isCompat t then Lc else Lf / rSplit + slack t
  /-- Width sufficiency: `cMax * (subCap Lc Lf t + 1) < w` whenever `max (aMax * Lf) w₀ ≤ w` and
  `cMax * (Lc + 1) < w`. -/
  cMax_subCap_lt : ∀ Lc Lf w t, max (aMax * Lf) w₀ ≤ w → cMax * (Lc + 1) < w →
    cMax * (subCap Lc Lf t + 1) < w
  /-- Every sub-table operation is compatible at exponent `cMax`. -/
  subOps_compatible : ∀ t, CompatibleAt cMax (subOps t)
  /-- Combined table-size bound `C * (2 ^ ((cMax + 1) * Lc) + 2 ^ (ε * Lf))` over all sub-tables. -/
  size_bound : ∃ C : ℕ, ∀ Lc Lf,
    ((∑ t : Fin qTab, 2 ^ (subCap Lc Lf t + 1) * 2 ^ (cMax * (subCap Lc Lf t + 1)) : ℕ) : ℝ) ≤
      (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))
  /-- Emitted code never reads the machine word width `w`. -/
  not_readsWidth : ∀ {r} env i rk rx dst scr, ¬(emitOp (r := r) env i rk rx dst scr).ReadsWidth
  /-- Frontier-bounded execution contract for `emitOp` against any admissible `TableBank`. -/
  execBounded : ∀ {r w Lc Lf} (bank : TableBank S qTab) (env : Fin (4 * qTab + 1) → Fin r)
    (i : Fin (F.qCompat + F.qFriendly)) (rk rx dst : Fin r) (scr : Fin nScr → Fin r)
    (d : Data r) (v : ℕ), bank.ops = subOps → bank.caps = subCap Lc Lf → bank.Ok w →
    bank.Rep d.mem → max (aMax * Lf) w₀ ≤ w → Function.Injective scr →
    (∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u) → d.Bounded w →
    d.regs ∘ env = bank.env →
    (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![d.regs rk, d.regs rx] =
      some v →
    ∃ y, ExecBounded w bank.tableEnd (emitOp env i rk rx dst scr) d y K ∧ y.mem = d.mem ∧
      y.regs dst = v ∧ ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg

private structure MixedPlan (F : MixedOpFamily) where
  qF : Fin F.qFriendly → ℕ
  opsF : ∀ j, Fin (qF j) → BitOp
  sF : Fin F.qFriendly → ℕ
  nRegF : Fin F.qFriendly → ℕ
  srcLF : ∀ j, Fin (nRegF j)
  srcXF : ∀ j, Fin (nRegF j)
  dstF : ∀ j, Fin (nRegF j)
  codeF : ∀ j, Code (extendBitOps .standard (opsF j) (fun _ => none)) (nRegF j)
  rMax : ℕ
  hrMax : ∀ j, nRegF j ≤ rMax
  qTab : ℕ
  equiv : (Fin F.qCompat ⊕ Σ j : Fin F.qFriendly, Fin (qF j)) ≃ Fin qTab

private def mixedSubOps {F : MixedOpFamily} (P : MixedPlan F) : Fin P.qTab → BitOp :=
  fun t => Sum.elim F.compat (fun p => P.opsF p.1 p.2) (P.equiv.symm t)

private def mixedSubCap {F : MixedOpFamily} (P : MixedPlan F) (r Lc Lf : ℕ) : Fin P.qTab → ℕ :=
  fun t => Sum.elim (fun _ => Lc) (fun p => Lf / r + P.sF p.1) (P.equiv.symm t)

private def mixedEmitOp {S : StorageBackend} (E : LookupEmitter S) {F : MixedOpFamily}
    (P : MixedPlan F) {r' : ℕ} (env : Fin (4 * P.qTab + 1) → Fin r')
    (i : Fin (F.qCompat + F.qFriendly)) (rk rx dst : Fin r')
    (scr : Fin (P.rMax + E.nScr) → Fin r') : Code .standard r' :=
  if hi : i.val < F.qCompat then
    let t := P.equiv (.inl ⟨i.val, hi⟩)
    E.emit (fun b => env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩))
      (env (Fin.natAdd (4 * P.qTab) 0)) rk rx dst (fun s => scr ⟨s.val, by omega⟩)
  else
    let j : Fin F.qFriendly :=
      ⟨i.val - F.qCompat, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩
    let regMap (a : Fin (P.nRegF j)) : Fin r' :=
      scr ⟨a.val, Nat.lt_add_right E.nScr (a.isLt.trans_le (P.hrMax j))⟩
    let scrE (s : Fin E.nScr) : Fin r' := scr ⟨P.rMax + s.val, by omega⟩
    mixedFriendlyBodyCode E env (fun u => P.equiv (.inr ⟨j, u⟩)) regMap scrE rk rx dst
      (P.srcLF j) (P.srcXF j) (P.dstF j) (P.codeF j)

private theorem mixedEmitOp_not_readsWidth {S : StorageBackend} (E : LookupEmitter S)
    {F : MixedOpFamily} (P : MixedPlan F) {r' : ℕ} (env : Fin (4 * P.qTab + 1) → Fin r')
    (i : Fin (F.qCompat + F.qFriendly)) (rk rx dst : Fin r')
    (scr : Fin (P.rMax + E.nScr) → Fin r') (hcodeF : ∀ j, ¬(P.codeF j).ReadsWidth) :
    ¬(mixedEmitOp E P env i rk rx dst scr).ReadsWidth := by
  dsimp only [mixedEmitOp, mixedFriendlyBodyCode]
  split_ifs with hi
  · exact E.not_readsWidth _ _ _ _ _ _
  · exact not_or.mpr ⟨clearMappedCode_not_readsWidth _, not_or.mpr
      ⟨clearMappedCode_not_readsWidth _, not_or.mpr ⟨id, not_or.mpr ⟨id, not_or.mpr
        ⟨expandCode_not_readsWidth (mixedFriendlyCompileOp_not_readsWidth E env _ _ _) (hcodeF _),
          id⟩⟩⟩⟩⟩

private theorem mixed_subCap_cMax_bound {F : MixedOpFamily} (P : MixedPlan F)
    {aMax cMax r w Lc Lf : ℕ} (haMax : 1 ≤ aMax) (h2c : 2 * cMax ≤ r)
    (hLc : cMax * (Lc + 1) < w) (hLf : aMax * Lf ≤ w)
    (hs : ∀ j, 2 * cMax * (P.sF j + 1) + 2 ≤ w) (t : Fin P.qTab) :
    cMax * (mixedSubCap P r Lc Lf t + 1) < w := by
  rcases h : P.equiv.symm t with _ | ⟨j, _⟩
  · simpa [mixedSubCap, h] using hLc
  · have := ((Nat.mul_le_mul_right (Lf / r) h2c).trans (Nat.mul_div_le Lf r))
    have := (Nat.le_mul_of_pos_left Lf haMax).trans hLf
    have := hs j
    simp only [mixedSubCap, h, Sum.elim_inr]
    nlinarith

private theorem mixed_emit_compat {S : StorageBackend} (E : LookupEmitter S) {F : MixedOpFamily}
    (P : MixedPlan F) {r r' w Lc Lf : ℕ} (bank : TableBank S P.qTab)
    (env : Fin (4 * P.qTab + 1) → Fin r') (i : Fin (F.qCompat + F.qFriendly))
    (hi : i.val < F.qCompat) (rk rx dst : Fin r') (scr : Fin (P.rMax + E.nScr) → Fin r')
    (d : Data r') (v : ℕ) (hops : bank.ops = mixedSubOps P)
    (hcaps : bank.caps = mixedSubCap P r Lc Lf) (hok : bank.Ok w) (hrep : bank.Rep d.mem)
    (hscr : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (hd : d.Bounded w) (henv : d.regs ∘ env = bank.env)
    (he : (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![d.regs rk, d.regs rx] =
      some v) :
    ∃ y, ExecBounded w bank.tableEnd (mixedEmitOp E P env i rk rx dst scr) d y E.cost ∧
      y.mem = d.mem ∧ y.regs dst = v ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  have hi_eq : Fin.castAdd F.qFriendly ⟨i.val, hi⟩ = i := Fin.ext rfl
  let t := P.equiv (.inl ⟨i.val, hi⟩)
  obtain ⟨hc_le, hrx2, hv_eq⟩ := extendBitOps_interp_inr he
  have hkc : d.regs rk ≤ Lc := hc_le Lc (by rw [← hi_eq, Fin.addCases_left])
  have hlay_e : d.regs ∘ (fun b => env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩)) =
      tableLayoutWords (bank.layouts t) := funext fun b => by
    rw [Function.comp_apply, ← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_layout]
  have hfr_ok : TableLayout.Ok S.toStorageOps (bank.layouts t)
      (d.regs (env (Fin.natAdd (4 * _) 0))) := by
    rw [← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_end]
    exact (hok.2 t).2.1
  obtain ⟨y, hy, hym, hyd, hyp⟩ := E.execBounded
    (fun b => env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩))
    (env (Fin.natAdd (4 * _) 0)) rk rx dst (fun s => scr ⟨s.val, by omega⟩)
    (bank.layouts t) (bank.caps t) (d.regs rk) ⟨d.regs rx, hrx2⟩ d
    (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (P.rMax + E.nScr) → ℕ) (hscr h)))
    (fun s => ⟨(hdis _).2.2.2 _, (hdis _).1, (hdis _).2.1, (hdis _).2.2.1,
      fun _ => (hdis _).2.2.2 _⟩) hd hlay_e (hok.2 t).1 hfr_ok (hok.2 t).2.2.1
    (hok.2 t).2.2.2 (by simpa [hcaps, mixedSubCap, t] using hkc) rfl rfl
  have hread := hrep t (d.regs rk) ⟨d.regs rx, hrx2⟩ (by simpa [hcaps, mixedSubCap, t] using hkc)
  have hv_compat : F.compat ⟨i.val, hi⟩ (d.regs rk) ⟨d.regs rx, hrx2⟩ = v := by
    rw [hv_eq]
    conv_rhs => rw [← hi_eq, Fin.addCases_left]
  refine ⟨y, ?_, hym, (by simpa [hyd, hops, mixedSubOps, t, hv_compat] using hread),
    fun reg hdst hns => hyp reg hdst fun s => hns ⟨s.val, by omega⟩⟩
  rw [← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_end] at hy
  simpa [mixedEmitOp, hi] using hy

private theorem mixed_emit_friendly {S : StorageBackend} (E : LookupEmitter S) {F : MixedOpFamily}
    (P : MixedPlan F) (aF TF w0F : Fin F.qFriendly → ℕ)
    (hsrcF : ∀ j, P.srcLF j ≠ P.srcXF j) (hregF : ∀ j, IsRegOnlyCode (P.codeF j))
    {r aMax cMax r' w Lc Lf : ℕ}
    (hrunF : ∀ j L w (x : Fin (2 ^ L)) (d : Data (P.nRegF j)),
      max (aF j * L) (w0F j) ≤ w → d.Bounded w → d.regs (P.srcLF j) = L →
      d.regs (P.srcXF j) = x.val →
      ∃ y, ExecWithin w (capBitOps (L / r + P.sF j) (P.codeF j)) d y (TF j) ∧
        y.regs (P.dstF j) = F.friendly j L x)
    (hc2 : 2 ≤ cMax) (h2c : 2 * cMax ≤ r) (haMax : ∀ j, aF j ≤ aMax) (haMax1 : 1 ≤ aMax)
    (bank : TableBank S P.qTab) (env : Fin (4 * P.qTab + 1) → Fin r')
    (i : Fin (F.qCompat + F.qFriendly)) (hni : ¬i.val < F.qCompat) (rk rx dst : Fin r')
    (scr : Fin (P.rMax + E.nScr) → Fin r') (d : Data r') (v : ℕ)
    (hops : bank.ops = mixedSubOps P) (hcaps : bank.caps = mixedSubCap P r Lc Lf)
    (hok : bank.Ok w) (hrep : bank.Rep d.mem)
    (haw : max (aMax * Lf) (max (Finset.univ.sup w0F)
      (2 * cMax * (Finset.univ.sup P.sF + 1) + 2)) ≤ w)
    (hscr : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (hd : d.Bounded w) (henv : d.regs ∘ env = bank.env)
    (he : (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![d.regs rk, d.regs rx] =
      some v) :
    ∃ y, ExecBounded w bank.tableEnd (mixedEmitOp E P env i rk rx dst scr) d y
        (P.rMax + E.nScr + 3 + max 1 (E.cost + E.nScr) * Finset.univ.sup TF) ∧
      y.mem = d.mem ∧ y.regs dst = v ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  let j : Fin F.qFriendly :=
    ⟨i.val - F.qCompat, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hni) i.isLt⟩
  have hi_eq : Fin.natAdd F.qCompat j = i :=
    Fin.ext (by simp [j, Nat.add_sub_cancel' (Nat.not_lt.mp hni)])
  obtain ⟨hc_le, hrx2, hv_eq⟩ := extendBitOps_interp_inr he
  have hkf : d.regs rk ≤ Lf := hc_le Lf (by rw [← hi_eq, Fin.addCases_right])
  have hcF : Lf / r + P.sF j + 1 < w := by
    have := (Nat.mul_le_mul_right (Lf / r) h2c).trans (Nat.mul_div_le Lf r)
    have := (Nat.le_mul_of_pos_left Lf haMax1).trans ((le_max_left _ _).trans haw)
    have := Finset.le_sup (f := P.sF) (Finset.mem_univ j)
    have : 2 * cMax * (Finset.univ.sup P.sF + 1) + 2 ≤ w :=
      (le_max_right _ _).trans ((le_max_right _ _).trans haw)
    nlinarith
  let d₀ : Data (P.nRegF j) :=
    { regs := Function.update (Function.update (fun _ => 0) (P.srcLF j) (d.regs rk))
        (P.srcXF j) (d.regs rx), mem := d.mem }
  obtain ⟨y₀, hy₀, hy₀_dst⟩ := hrunF j (d.regs rk) w ⟨d.regs rx, hrx2⟩ d₀ (max_le
    ((Nat.mul_le_mul_left (aF j) hkf).trans
      ((Nat.mul_le_mul_right Lf (haMax j)).trans ((le_max_left _ _).trans haw)))
    ((Finset.le_sup (f := w0F) (Finset.mem_univ j)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans haw))))
    (pairData_bounded (P.srcLF j) (P.srcXF j) (hd.1 rk) (hd.1 rx) hd.2)
    (by simp [d₀, hsrcF j]) (by simp [d₀])
  have hy₀' := hy₀.mapSimulates (localCappedSim .standard (P.opsF j)
    (Nat.add_le_add_right (Nat.div_le_div_right hkf) (P.sF j)))
  rw [capBitOps_mapSimulates_capped] at hy₀'
  obtain ⟨y, hy, hym, hyd, hyp⟩ := mixedFriendly_execBounded E bank env
    (fun u => P.equiv (.inr ⟨j, u⟩)) (P.opsF j) (capF := Lf / r + P.sF j) scr (P.hrMax j)
    rk rx dst (P.srcLF j) (P.srcXF j) (P.dstF j) (P.codeF j) (hregF j) (hsrcF j) hscr hdis
    (fun _ => by simp [hops, mixedSubOps]) (fun _ => by simp [hcaps, mixedSubCap])
    hok hrep hcF hd henv (x := ⟨d.regs rx, hrx2⟩) rfl rfl hy₀'
  have hcost_f : P.nRegF j + E.nScr + 3 + max 1 (E.cost + E.nScr) * TF j ≤
      P.rMax + E.nScr + 3 + max 1 (E.cost + E.nScr) * Finset.univ.sup TF := by
    have := P.hrMax j
    have := Finset.le_sup (f := TF) (Finset.mem_univ j)
    gcongr
  have hv_friendly : F.friendly j (d.regs rk) ⟨d.regs rx, hrx2⟩ = v := by
    rw [hv_eq, ← hi_eq, Fin.addCases_right]
  refine ⟨y, ?_, hym, hyd.trans (hy₀_dst.trans hv_friendly), hyp⟩
  simpa [mixedEmitOp, hni] using hy.mono hcost_f

private theorem mixed_subOps_compatible {F : MixedOpFamily} (P : MixedPlan F)
    (cC : Fin F.qCompat → ℕ) (hcC : ∀ i, CompatibleAt (cC i) (F.compat i))
    (cFOp : ∀ j, Fin (P.qF j) → ℕ) (hcFOp : ∀ j u, CompatibleAt (cFOp j u) (P.opsF j u))
    (t : Fin P.qTab) :
    CompatibleAt (max 2 (max (Finset.univ.sup cC)
      (Finset.univ.sup fun j => Finset.univ.sup (cFOp j)))) (mixedSubOps P t) := by
  rcases h : P.equiv.symm t with i | ⟨j, u⟩
  · simpa [mixedSubOps, h] using (hcC i).mono
      ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _) |>.trans (le_max_right _ _))
  · simpa [mixedSubOps, h] using (hcFOp j u).mono ((Finset.le_sup (Finset.mem_univ u)).trans
      (Finset.le_sup (f := fun j => Finset.univ.sup (cFOp j)) (Finset.mem_univ j)) |>.trans
      (le_max_right _ _) |>.trans (le_max_right _ _))

private theorem mixed_slack_lt {qC qF qTab cMax : ℕ} (sF : Fin qF → ℕ) (qFSub : Fin qF → ℕ)
    (equiv : (Fin qC ⊕ Σ j : Fin qF, Fin (qFSub j)) ≃ Fin qTab) (hc2 : 2 ≤ cMax) (w₀ : ℕ)
    (hw0_s : 2 * cMax * (Finset.univ.sup sF + 1) + 2 ≤ w₀) (t : Fin qTab) :
    Sum.elim (fun _ => 0) (fun p : Σ j : Fin qF, Fin (qFSub j) => sF p.1) (equiv.symm t) < w₀ := by
  rcases h : equiv.symm t with _ | ⟨j, _⟩
  · simpa [Sum.elim_inl, h] using (by omega : 0 < w₀)
  · have := Finset.le_sup (f := sF) (Finset.mem_univ j)
    simp only [Sum.elim_inr]
    nlinarith

private theorem MixedOpFamily.exists_lowering_aux (F : MixedOpFamily) (S : StorageBackend)
    {ε : ℝ} (hε : 0 < ε) (aF : Fin F.qFriendly → ℕ)
    (qF : Fin F.qFriendly → ℕ) (opsF : ∀ j, Fin (qF j) → BitOp)
    (hopsF : ∀ j i, LookupTableCompatible (opsF j i))
    (hstepF : ∀ j r, 1 ≤ r → ∃ s T w₀ nReg, ∃ (srcL srcX dst : Fin nReg)
        (code : Code (extendBitOps .standard (opsF j) (fun _ => none)) nReg),
        srcL ≠ srcX ∧ IsRegOnlyCode code ∧ ¬code.ReadsWidth ∧
        ∀ L w (x : Fin (2 ^ L)) (d : Data nReg), max (aF j * L) w₀ ≤ w → d.Bounded w →
          d.regs srcL = L → d.regs srcX = x.val →
          ∃ y, ExecWithin w (capBitOps (L / r + s) code) d y T ∧ y.regs dst = F.friendly j L x) :
    ∃ L : MixedLowering F S ε, L.aMax = max 1 (Finset.univ.sup aF) := by
  let aMax := max 1 (Finset.univ.sup aF)
  choose cC hcC using F.compat_ok
  choose cFOp hcFOp using hopsF
  let cMax := max 2 (max (Finset.univ.sup cC) (Finset.univ.sup fun j => Finset.univ.sup (cFOp j)))
  obtain ⟨r, hr1, h2c, hLr⟩ := mixed_div_bound cMax hε
  choose sF TF w0F nRegF srcLF srcXF dstF codeF hsrcF hregF hnwF hrunF using fun j => hstepF j r hr1
  let rMax := Finset.sup Finset.univ nRegF
  let E := Classical.choice S.exists_lookupEmitter
  let qTab := Fintype.card (Fin F.qCompat ⊕ Σ j : Fin F.qFriendly, Fin (qF j))
  let equiv := Fintype.equivFin (Fin F.qCompat ⊕ Σ j : Fin F.qFriendly, Fin (qF j))
  let P : MixedPlan F := ⟨qF, opsF, sF, nRegF, srcLF, srcXF, dstF, codeF, rMax,
    fun j => Finset.le_sup (f := nRegF) (Finset.mem_univ j), qTab, equiv⟩
  let K := max 1 (max E.cost (rMax + E.nScr + 3 + max 1 (E.cost + E.nScr) * Finset.univ.sup TF))
  let w₀ := max (r + 1) (max (Finset.univ.sup w0F) (2 * cMax * (Finset.univ.sup sF + 1) + 2))
  let isCompat : Fin qTab → Bool := fun t => (equiv.symm t).isLeft
  let slack : Fin qTab → ℕ := fun t => Sum.elim (fun _ => 0) (fun p => sF p.1) (equiv.symm t)
  refine ⟨⟨aMax, qTab, cMax, rMax + E.nScr, K, w₀, r, mixedSubOps P, isCompat, slack,
    mixedSubCap P r, mixedEmitOp E P, le_max_left _ _, le_max_left _ _, le_max_left _ _, hr1,
    lt_of_lt_of_le (Nat.lt_succ_self r) (le_max_left _ _),
    mixed_slack_lt sF qF equiv (le_max_left _ _) w₀ ((le_max_right _ _).trans (le_max_right _ _)),
    fun _ _ t => by
      rcases h : equiv.symm t with _ | _ <;> simp [mixedSubCap, P, isCompat, slack, h],
    fun Lc Lf w t haw hcw => mixed_subCap_cMax_bound P (le_max_left _ _) h2c hcw
      ((le_max_left _ _).trans haw) (fun j => (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ j)))) 2).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans haw)))) t,
    mixed_subOps_compatible P cC hcC cFOp hcFOp,
    friendly_exp_sum_bound sF qF equiv (mixedSubCap P r) (fun _ _ _ => by simp [mixedSubCap, P])
      (fun _ _ _ _ => by simp [mixedSubCap, P]) hLr,
    fun env i rk rx dst scr => mixedEmitOp_not_readsWidth E P env i rk rx dst scr hnwF,
    fun {r' w Lc Lf} bank env i rk rx dst scr d v hops hcaps hok hrep haw hscr hdis hd henv
        he => ?_⟩, rfl⟩
  by_cases hi : i.val < F.qCompat
  · obtain ⟨y, hy, hym, hyd, hyp⟩ := mixed_emit_compat E P bank env i hi rk rx dst
      scr d v hops hcaps hok hrep hscr hdis hd henv he
    exact ⟨y, hy.mono ((le_max_left _ _).trans (le_max_right _ _)), hym, hyd, hyp⟩
  · obtain ⟨y, hy, hym, hyd, hyp⟩ := mixed_emit_friendly E P aF TF w0F hsrcF hregF hrunF
      (le_max_left _ _) h2c (fun j => (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _))
      (le_max_left _ _) bank env i hi rk rx dst scr d v hops hcaps hok hrep (max_le
        ((le_max_left _ _).trans haw) ((le_max_right _ _).trans ((le_max_right _ _).trans haw)))
      hscr hdis hd henv he
    exact ⟨y, hy.mono ((le_max_right _ _).trans (le_max_right _ _)), hym, hyd, hyp⟩

/-- Lowers a `MixedOpFamily` into bounded lookup tables (`subOps`, `subCap`) over `S` and a
width-independent emitter `emitOp` with table-size bound
`C * (2 ^ ((cMax + 1) * Lc) + 2 ^ (ε * Lf))`, bundled in `MixedLowering`. -/
theorem MixedOpFamily.exists_lowering (F : MixedOpFamily) (S : StorageBackend) {ε : ℝ}
    (hε : 0 < ε) : Nonempty (MixedLowering F S ε) := by
  choose aF _ qF opsF hopsF hstepF using F.friendly_ok
  obtain ⟨L, _⟩ := F.exists_lowering_aux S hε aF qF opsF hopsF hstepF
  exact ⟨L⟩

/-- Companion to `MixedOpFamily.exists_lowering` returning `L.aMax = 1` when every friendly op
satisfies `FullWordFriendly`, allowing exact `L = w`. -/
theorem MixedOpFamily.exists_lowering_widthOne (F : MixedOpFamily) (S : StorageBackend)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : MixedLowering F S ε, L.aMax = 1 := by
  choose qF opsF hopsF hstepF using hfull
  have haOne : max 1 (Finset.univ.sup (fun _ : Fin F.qFriendly => 1)) = 1 :=
    Nat.le_antisymm (max_le le_rfl (Finset.sup_le fun _ _ => le_rfl)) (le_max_left _ _)
  obtain ⟨L, ha⟩ := F.exists_lowering_aux S hε (fun _ => 1) qF opsF hopsF
    (fun j r hr => by simpa [Nat.one_mul] using hstepF j r hr)
  exact ⟨L, ha.trans haOne⟩

/-- Bound `1 + 2 ^ ((min δ 1 / max Cw 1) * L)` by `3 * (max M 1) ^ δ` when `L ≤ logWidth Cw M`. -/
theorem two_pow_logWidth_rpow_le {L Cw M : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hL : L ≤ logWidth Cw M) :
    (1 : ℝ) + (2 : ℝ) ^ ((min δ 1 / (max Cw 1 : ℕ)) * (L : ℝ)) ≤
      3 * (max M 1 : ℝ) ^ δ := by
  let δ' := min δ 1
  let Cw' := max Cw 1
  have hCw' : (0 : ℝ) < (Cw' : ℝ) := by exact_mod_cast (by omega : 0 < Cw')
  have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
  have hM1 : (1 : ℝ) ≤ (max M 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ max M 1)
  have hLw_log : (L : ℝ) ≤ (Cw' : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) := by
    exact_mod_cast hL.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hexp : (δ' / (Cw' : ℝ)) * (L : ℝ) ≤ δ' * ((Nat.log 2 M + 1 : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hLw_log (by positivity)).trans_eq (by field_simp)
  have hlogM : (2 : ℝ) ^ (Nat.log 2 M + 1 : ℕ) ≤ 2 * (max M 1 : ℝ) := by
    exact_mod_cast (show 2 ^ (Nat.log 2 M + 1) ≤ 2 * max M 1 by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · decide
      · rw [pow_succ']
        exact Nat.mul_le_mul_left 2 ((Nat.pow_log_le_self 2 hM.ne').trans (le_max_left _ _)))
  have hpow2 : (2 : ℝ) ^ ((δ' / (Cw' : ℝ)) * (L : ℝ)) ≤ 2 * (max M 1 : ℝ) ^ δ := by
    calc (2 : ℝ) ^ ((δ' / (Cw' : ℝ)) * (L : ℝ))
        ≤ (2 : ℝ) ^ (δ' * ((Nat.log 2 M + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ((2 : ℝ) ^ (Nat.log 2 M + 1 : ℕ)) ^ δ' := by
          rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (2 * (max M 1 : ℝ)) ^ δ' := Real.rpow_le_rpow (by positivity) hlogM hδ'0.le
      _ = (2 : ℝ) ^ δ' * (max M 1 : ℝ) ^ δ' := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ 2 * (max M 1 : ℝ) ^ δ := mul_le_mul
          (by simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (min_le_right δ 1))
          (Real.rpow_le_rpow_of_exponent_le hM1 (min_le_left δ 1)) (by positivity) (by norm_num)
  have h1le : (1 : ℝ) ≤ (max M 1 : ℝ) ^ δ := Real.one_le_rpow hM1 hδ.le
  linarith

/-- Multiply `two_pow_logWidth_rpow_le` by a natural factor `C₀`. -/
theorem bound_of_logWidth {C₀ L Cw M x : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hL : L ≤ logWidth Cw M)
    (hx : (x : ℝ) ≤ (C₀ : ℝ) * (1 + (2 : ℝ) ^ ((min δ 1 / (max Cw 1 : ℕ)) * (L : ℝ)))) :
    (x : ℝ) ≤ ((3 * C₀ : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ :=
  (hx.trans (mul_le_mul_of_nonneg_left (two_pow_logWidth_rpow_le hδ hL) (by positivity))).trans_eq
    (by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      ring)

end Cslib.WordRAM.FourRussians

