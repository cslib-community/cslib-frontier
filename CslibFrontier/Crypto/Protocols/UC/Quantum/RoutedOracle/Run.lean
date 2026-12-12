/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Theorem
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleStartState

/-!
# Exact output laws for the routed typed oracle

The caller may start with quantum advice entangled with a finite reference. The oracle's own
wires start at zero. Uniformly sampling a typed table and running the compressed database give
the same distribution, including after adaptive queries and classical reads.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.FreshPair
  Cslib.Crypto.Protocols.UC.Quantum.Extraction Matrix Finset
open Cslib.Quantum.TableRegister hiding valueProj
open scoped Kronecker NNReal ENNReal

variable {X : Type} [Fintype X] {n : ℕ} {WZ : Type} [Wires WZ]
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- The program's wires of the table oracle's joint register sit first in the compressed
oracle's. -/
private theorem progPos_progEmb (i : Fin (Wires.card WZ)) :
    progPos (progEmb (X := X) (n := n) WZ) (Fin.castAdd 0 i) =
      Fin.castAdd (Wires.card (ROWires X n)) i := by
  have h1 : Wires.equiv (W := WZ ⊕ Empty) (Sum.inl ((Wires.equiv (W := WZ)).symm i)) =
      Fin.castAdd 0 i := by
    rw [wires_equiv_inl, Equiv.apply_symm_apply]
    rfl
  rw [← h1, progPos_equiv]
  change Wires.equiv (W := WZ ⊕ ROWires X n) (Sum.inl ((Wires.equiv (W := WZ)).symm i)) = _
  rw [wires_equiv_inl, Equiv.apply_symm_apply]

omit [Fintype Ref] [DecidableEq Ref] in
/-- **The program's register alone, in the compressed oracle's joint register**: its wires
first, every other wire `0`. -/
private theorem devEmb_progEmb (zW : Fin (Wires.card (WZ ⊕ Empty)) → Bool) (r : Ref) :
    DBLayout.devEmb Ref (avoids_progEmb (X := X) (n := n) WZ) (zW, r) =
      (zeroIndex (Wires.card (ROWires X n))
        (fun i : Fin (Wires.card WZ) => zW (Fin.castAdd 0 i)), r) := by
  refine Prod.ext ?_ rfl
  funext j
  change DBLayout.assemble (jointLayout WZ) (progEmb WZ) zW (dbEmbed X n fun _ => none) j = _
  induction j using Fin.addCases with
  | left i =>
    have h := DBLayout.assemble_progPos (jointLayout (X := X) (n := n) WZ) (progEmb WZ) zW
      (dbEmbed X n fun _ => none) (Fin.castAdd 0 i)
    rw [progPos_progEmb] at h
    rw [h]
    exact (Fin.append_left (fun i => zW (Fin.castAdd 0 i)) (fun _ => false) i).symm
  | right k =>
    by_cases hdb : ∃ p, (jointLayout (X := X) (n := n) WZ).dbPos p = Fin.natAdd _ k
    · obtain ⟨p, hp⟩ := hdb
      rw [← hp, (avoids_progEmb WZ).assemble_dbPos, hp]
      simp [zeroIndex]
    · rw [DBLayout.assemble_of_not _ _ _ _ _ hdb]
      · simp [zeroIndex]
      · rintro ⟨i, hi⟩
        rw [show i = Fin.castAdd 0 (i : Fin (Wires.card WZ)) from rfl, progPos_progEmb] at hi
        exact absurd (congrArg Fin.val hi) (by simp; omega)

/-- **The bridge's start state is the compressed oracle's**: the program's state with the table
oracle's (empty) register, embedded with every other wire `0`, is the program's state with the
compressed oracle's register at `0`. -/
theorem embedVec_devEmb_zeroExtVec (ψ : EuclideanSpace ℂ (ClosedDev WZ Ref)) :
    embedVec (DBLayout.devEmb Ref (avoids_progEmb (X := X) (n := n) WZ))
        (zeroExtVec (Wires.card Empty) ψ) =
      zeroExtVec (Wires.card (ROWires X n)) ψ := by
  ext ⟨z, r⟩
  by_cases hz : ∃ x, zeroIndex (Wires.card (ROWires X n)) x = z
  · obtain ⟨x, rfl⟩ := hz
    have h1 : ((zeroIndex (Wires.card (ROWires X n)) x, r) :
        ClosedDev (WZ ⊕ ROWires X n) Ref) =
        DBLayout.devEmb Ref (avoids_progEmb (X := X) (n := n) WZ)
          (zeroIndex (Wires.card Empty) x, r) := by
      rw [devEmb_progEmb]
      congr 2
      funext i
      exact (Fin.append_left x (fun _ => false) i).symm
    have hR : (zeroExtVec (Wires.card (ROWires X n)) ψ).ofLp
        (zeroIndex (Wires.card (ROWires X n)) x, r) = ψ.ofLp (x, r) :=
      embedVec_apply_embed (e := zeroExtEmb _) ψ (x, r)
    rw [hR, h1, embedVec_apply_embed]
    exact embedVec_apply_embed (e := zeroExtEmb _) ψ (x, r)
  · rw [embedVec_apply_of_not, zeroExtVec, embedVec_apply_of_not]
    · rintro ⟨⟨x, r'⟩, h⟩
      exact hz ⟨x, congrArg Prod.fst h⟩
    · rintro ⟨⟨zW, r'⟩, h⟩
      rw [devEmb_progEmb] at h
      exact hz ⟨_, congrArg Prod.fst h⟩

variable [DecidableEq X] {A : X → Type} [∀ x, Fintype (A x)]
  [∀ x, Nonempty (A x)] [∀ x, DecidableEq (A x)] {a : ℕ} {β : Type}
  (addr : (Fin a → Bool) → Option X) (enc : (x : X) → A x ↪ (Fin n → Bool))

private theorem run_eq_pure [Finite β]
    (Z : ProbOracleComp (QPorts WZ (Port.Lend (X := X) a n) (Port.Reply A)) β)
    {ψ : EuclideanSpace ℂ (ClosedDev WZ Ref)} (hψ : ‖ψ‖ = 1) :
    (CompressedRO A addr enc).run Z (pureDeviceState ψ hψ) =
      (TableRO A addr enc).run Z (pureDeviceState ψ hψ) := by
  classical
  let := Fintype.ofFinite β
  let ψ₀ := zeroExtVec (Wires.card Empty) ψ
  have h₀ : ‖ψ₀‖ = 1 := (norm_zeroExtVec _ ψ).trans hψ
  have h₁ := (norm_zeroExtVec (Wires.card (ROWires X n)) ψ).trans hψ
  rw [QMachine.run_of_init_pure _ Z _ () rfl, QMachine.run_eq_bind,
    zeroExtend_pureDeviceState, zeroExtend_pureDeviceState]
  ext b
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  change _ = (((ProbComp.uniform (Table A)).eval.bind _) b).toReal
  rw [ProbComp.eval_uniform, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun T _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_mul, Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [← Finset.mul_sum]
  let score (v : β) : ℝ := if v = b then 1 else 0
  have h := runFrom_pathMass_eq_histMass addr enc Z (PurifiedOracle.allPlus ψ₀) score
  rw [pathMass_allPlus_eq_expect (V := WZ ⊕ Empty) (Ref := Ref) (Val := A) _ ψ₀ h₀,
    DBLayout.typedBridge_allPlus,
    RoutedOracle.embedVec_devEmb_zeroExtVec,
    histMass_eq_sum_runWith (V := WZ ⊕ ROWires X n) _ _ h₁] at h
  simpa only [score, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using h.symm

/-- The compressed and uniform-table oracles have the same output law from any mixed input. -/
private theorem run_eq_finite [Finite β]
    (Z : ProbOracleComp (QPorts WZ (Port.Lend (X := X) a n) (Port.Reply A)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (CompressedRO A addr enc).run Z ρ = (TableRO A addr enc).run Z ρ := by
  obtain ⟨p, φ, hφ, hρ⟩ := QMachine.run_eq_bind_pure ρ
  rw [hρ (CompressedRO A addr enc), hρ (TableRO A addr enc)]
  exact congrArg p.bind (funext fun i => run_eq_pure addr enc _ (hφ i))

/-- The two oracle machines agree for every adaptive caller, with arbitrary outputs and an
arbitrary joint input state on the caller and its reference. -/
theorem run_compressed_eq_table
    (Z : ProbOracleComp (QPorts WZ (Port.Lend (X := X) a n) (Port.Reply A)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (CompressedRO A addr enc).run Z ρ = (TableRO A addr enc).run Z ρ :=
  QMachine.run_eq_of_bool _ _ ρ (fun B => run_eq_finite addr enc B ρ) Z

end Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle
