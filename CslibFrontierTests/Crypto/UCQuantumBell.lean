/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit

/-!
# A Bell pair shared by the environment and the adversary

The environment has two wires, starting in `|00⟩`. It prepares the Bell pair
`(|00⟩ + |11⟩)/√2` with a Hadamard and a controlled NOT, and calls the adversary, lending it the
second wire. The adversary, a quantum machine with no register of its own, measures the lent wire
and reports the bit; the environment then measures its first wire. The protocol is a classical
one-party protocol (`Protocol.toQ`). `bell_law` gives the law of the environment's output in
`qexec`: the two bits are equal, and each is uniform.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.UCQuantumBell

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-! ### Helpers -/

/-- The amplitude of a placed gate's image of a basis vector. -/
private theorem place_ket_apply {N k : ℕ} (w : Fin k ↪ Fin N) (U : Gate k) (x y : Fin N → Bool) :
    ((place w U : Matrix _ _ ℂ).toEuclideanLin (ket x)).ofLp y = (place w U : Matrix _ _ ℂ) y x :=
  PlacedGate.eval_ket_apply ⟨k, U, w⟩ x y

private theorem map_fst_bindOnSupport_pure {α β γ : Type} (p : PMF α) (g : α → β)
    (t : (a : α) → a ∈ p.support → γ) :
    (p.bindOnSupport fun a h => PMF.pure (g a, t a h)).map Prod.fst = p.map g := by
  rw [← PMF.bind_pure_comp, ← PMF.bindOnSupport_eq_bind, PMF.bindOnSupport_bindOnSupport]
  simp only [PMF.pure_bindOnSupport, Function.comp_apply]
  rw [PMF.bindOnSupport_eq_bind (f := fun a => PMF.pure (g a))]
  exact PMF.bind_pure_comp g p

/-! ### The protocol, the adversary and the environment -/

/-- One party that answers every input, and a network port that answers every query. -/
abbrev echo : Protocol 1 Unit Unit Unit Unit := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (some (), s)
      | .inr _ => fun s => pure ((), s) }

/-- `echo` as a quantum protocol: no register, and its ports lend nothing. -/
abbrev echoQ : QProtocol 1 Unit Unit Unit Unit (fun _ => Empty) (fun _ _ => Empty)
    (fun _ _ => Empty) :=
  Protocol.toQ echo

/-- The adversary's ports in an activation that is lent one wire: the device of its (empty)
register and the lent wire, and the protocol's routed network port. -/
abbrev AdvPorts := QPorts (Empty ⊕ Fin 1)
  (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Unit => Empty))
  (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit))

/-- Read the lent wire. -/
abbrev readLent : QOp (Empty ⊕ Fin 1) := ⟨1, Function.Embedding.inr, .measure⟩

/-- An adversary with no register: each call lends it one wire, which it measures, reporting the
bit. -/
abbrev reader : QExecAdversary 1 Unit Unit Unit Unit Unit Bool (fun _ _ => Empty)
    (fun _ _ => Empty) (fun _ _ => Fin 1) where
  Reg _ := Empty
  machine _ _ :=
    { State := Unit
      init := pure ()
      handle _ := fun s => do
        let b ← ProbOracleComp.query (spec := AdvPorts) (.inl readLent)
        pure (b 0, s) }

/-- The environment's ports: the device of its two wires, the party port and the adversary, whose
calls lend one wire. -/
abbrev EnvPorts :=
  QPorts (Fin 2) (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Unit => Fin 1))
  (execSpec 1 Unit Unit Unit Bool)

/-- The environment's first wire. -/
def first : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The environment's second wire, which it lends. -/
def second : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Hadamard on the first wire. -/
noncomputable abbrev hadFirst : QOp (Fin 2) := ⟨1, first, .unitary Gate.hadamard⟩

/-- Controlled NOT from the first wire to the second. -/
noncomputable abbrev cnotOp : QOp (Fin 2) := ⟨2, Function.Embedding.refl _, .unitary Gate.cnot⟩

/-- Read the first wire. -/
abbrev readFirst : QOp (Fin 2) := ⟨1, first, .measure⟩

/-- Prepare a Bell pair from `|00⟩`, lend its second half to the adversary, read the first half,
and report `f` of the environment's bit and the adversary's bit. -/
noncomputable def bellProg (f : Bool → Bool → Bool) : ProbOracleComp EnvPorts Bool := do
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inl hadFirst)
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inl cnotOp)
  let a ← ProbOracleComp.query (spec := EnvPorts) (.inr ⟨.inr (), second⟩)
  let z ← ProbOracleComp.query (spec := EnvPorts) (.inl readFirst)
  pure (f (z 0) a)

/-- The environment: two wires in `|00⟩`, running `bellProg f`. -/
noncomputable abbrev bellEnv (f : Bool → Bool → Bool) :
    QEnvironment 1 Unit Unit Unit Bool (fun _ _ => Empty) (fun _ _ => Fin 1) where
  Reg _ := Fin 2
  init _ _ := basis fun _ => false
  prog _ _ := bellProg f

/-! ### The execution -/

/-- The joint register: the environment's wires, the adversary's and the protocol's. -/
abbrev Sys := Fin 2 ⊕ (Empty ⊕ Empty)

/-- The closed system, placed below the environment: `qexecMachine` hosted on its wires. -/
abbrev BellSys (κ : ℕ) := (qexecMachine echoQ reader κ ∅).host (Fin 2)

/-- The only state of the closed system. -/
def sysState (κ : ℕ) : (qexecMachine echoQ reader κ ∅).State := ((), ())

/-- The device of the joint register, the only import of the closed system. -/
abbrev SysPorts := QPorts Sys (fun _ : Empty => Empty) OracleSpec.empty

/-- One activation of the adversary: it measures the lent wire, which lies at the environment's
second wire of the joint register. -/
theorem step_adv (κ : ℕ) (s : (BellSys κ).State) :
    ((BellSys κ).handle (.inr ⟨.inr (), second⟩)).run s =
      (fun b => (b 0, s)) <$> ProbOracleComp.query (spec := SysPorts)
        (.inl ⟨1, Function.Embedding.inr.trans (outerWires (OP := Empty) second), .measure⟩) := by
  erw [qexecMachine_host_adv]
  rfl

/-- The environment's program against the closed system is a device program on the joint
register. -/
theorem run_bell (κ : ℕ) (f : Bool → Bool → Bool) :
    (BellSys κ).runFrom (bellProg f) (sysState κ) = (do
      let _ ← ProbOracleComp.query (spec := SysPorts)
        (.inl ⟨1, first.trans Function.Embedding.inl, .unitary Gate.hadamard⟩)
      let _ ← ProbOracleComp.query (spec := SysPorts)
        (.inl ⟨2, (Function.Embedding.refl _).trans Function.Embedding.inl, .unitary Gate.cnot⟩)
      let a ← ProbOracleComp.query (spec := SysPorts)
        (.inl ⟨1, Function.Embedding.inr.trans (outerWires (OP := Empty) second), .measure⟩)
      let r ← ProbOracleComp.query (spec := SysPorts)
        (.inl ⟨1, first.trans Function.Embedding.inl, .measure⟩)
      pure (f (r 0) (a 0), sysState κ)) := by
  simp only [bellProg, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rfl

/-! ### Device lemmas -/

/-- `1/√2`. -/
noncomputable abbrev c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

/-- A placed classical reversible gate sends a basis vector to the basis vector `y` that agrees
with the permuted bits on the gate's wires and with the old ones elsewhere. -/
theorem perm_ket {N k : ℕ} (w : Fin k ↪ Fin N) (σ : Equiv.Perm (Fin k → Bool))
    (x y : Fin N → Bool) (hy : ∀ i, y (w i) = σ (x ∘ w) i)
    (hoff : ∀ j, (¬∃ i, w i = j) → y j = x j) :
    (place w (Gate.ofPerm σ) : Matrix _ _ ℂ).toEuclideanLin (ket x) = ket y := by
  have hy' : (splitEquiv w).symm (σ (x ∘ w), (splitEquiv w x).2) = y := by
    funext j
    by_cases hj : ∃ i, w i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [splitEquiv_symm_apply_wire, hy]
    · rw [splitEquiv_symm_apply_of_not _ _ _ _ hj, hoff j hj, splitEquiv_apply_snd]
  rw [← hy', ← PlacedGate.eval_ofPerm_ket σ w x]
  rfl

/-- A Hadamard on a wire in state `0` of a basis vector gives the equal superposition of that
vector and the one with the wire set. -/
theorem hadamard_ket {N : ℕ} (w : Fin 1 ↪ Fin N) (x : Fin N → Bool) (hx : x (w 0) = false) :
    (place w Gate.hadamard : Matrix _ _ ℂ).toEuclideanLin (ket x) =
      c • (ket x + ket (Function.update x (w 0) true)) := by
  have hoff : ∀ j, (¬∃ i, w i = j) ↔ j ≠ w 0 := fun j =>
    ⟨fun h hj => h ⟨0, hj.symm⟩, fun h ⟨i, hi⟩ => h (by rw [← hi, Subsingleton.elim i 0])⟩
  have hne : x ≠ Function.update x (w 0) true := fun h => by
    have := congrFun h (w 0)
    simp [hx] at this
  ext y
  rw [place_ket_apply, place_apply, Gate.hadamard_apply]
  simp only [Function.comp_apply, hx, Bool.and_false, Bool.false_eq_true, ite_false, one_mul,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply, smul_eq_mul, hoff]
  by_cases hyx : y = x
  · subst hyx
    simp [hne]
  by_cases hyx' : y = Function.update x (w 0) true
  · subst hyx'
    rw [ite_eq_left fun j hj => Function.update_of_ne hj _ _]
    simp [hne.symm]
  rw [ite_eq_right hyx, ite_eq_right hyx', ite_eq_right ?_]
  · simp
  intro hagree
  cases hy0 : y (w 0)
  · exact hyx (funext fun j => by
      by_cases hj : j = w 0
      · subst hj; rw [hy0, hx]
      · exact hagree j hj)
  · exact hyx' (funext fun j => by
      by_cases hj : j = w 0
      · subst hj; rw [hy0, Function.update_self]
      · rw [Function.update_of_ne hj]; exact hagree j hj)

/-! ### The Bell state -/

/-- The number of wires of the joint register. -/
abbrev N : ℕ := Wires.card Sys

/-- The joint wires of the Hadamard, the controlled NOT and the two readouts. -/
abbrev hadWires : Fin 1 ↪ Fin N :=
  (first.trans Function.Embedding.inl).trans Wires.equiv.toEmbedding
abbrev cnotWires : Fin 2 ↪ Fin N :=
  ((Function.Embedding.refl _).trans Function.Embedding.inl).trans Wires.equiv.toEmbedding
abbrev advRead : Fin 1 ↪ Fin N :=
  (Function.Embedding.inr.trans (outerWires (OP := Empty) second)).trans Wires.equiv.toEmbedding

theorem cnotWires_apply (i : Fin 2) : cnotWires i = i := rfl

/-- The joint Bell vector `(|00⟩ + |11⟩)/√2`, with a trivial reference. -/
noncomputable def bellVec : EuclideanSpace ℂ ((Fin N → Bool) × Unit) :=
  c • (ket ((fun _ => false), ()) + ket ((fun _ => true), ()))

theorem cnot_zero :
    (place cnotWires Gate.cnot : Matrix (Fin N → Bool) (Fin N → Bool) ℂ).toEuclideanLin
        (ket fun _ => false) = ket fun _ => false := by
  apply perm_ket
  · intro i
    fin_cases i <;> rfl
  · intro j hj
    exact absurd ⟨j, cnotWires_apply j⟩ hj

theorem cnot_one :
    (place cnotWires Gate.cnot : Matrix (Fin N → Bool) (Fin N → Bool) ℂ).toEuclideanLin
        (ket (Function.update (fun _ => false) (hadWires 0) true)) = ket fun _ => true := by
  apply perm_ket
  · intro i
    fin_cases i <;> rfl
  · intro j hj
    exact absurd ⟨j, cnotWires_apply j⟩ hj

theorem bell_density :
    (((basis (N := N) fun _ => false).evolve (place hadWires Gate.hadamard)).evolve
        (place cnotWires Gate.cnot)).density = pureState bellVec := by
  rw [DeviceState.evolve_density, DeviceState.evolve_density]
  simp only [basis]
  rw [← prodState_ket _ (), densityConj_kronecker_pureState, hadamard_ket _ _ rfl,
    densityConj_kronecker_pureState, map_smul, map_add, cnot_zero, cnot_one,
    prodState_smul_left, prodState_add_left, prodState_ket, prodState_ket]
  rfl

/-! ### The readouts -/

/-- The state after the environment's two gates. -/
noncomputable abbrev bellState : DeviceState N Unit Unit :=
  ((basis (N := N) fun _ => false).evolve (place hadWires Gate.hadamard)).evolve
    (place cnotWires Gate.cnot)

/-- The adversary's readout and the environment's readout. -/
abbrev readA (x : Fin N → Bool) : Fin 1 → Bool := x ∘ advRead
abbrev readZ (x : Fin N → Bool) : Fin 1 → Bool := x ∘ hadWires

theorem bellVec_apply (i : (Fin N → Bool) × Unit) :
    bellVec.ofLp i = c * ((if i = ((fun _ => false), ()) then 1 else 0) +
      (if i = ((fun _ => true), ()) then 1 else 0)) := by
  simp [bellVec, ket_apply, mul_add]

/-- Off the two basis vectors of the Bell pair the amplitude vanishes, and on them the two wires
agree. -/
theorem bellVec_eq_zero {i : (Fin N → Bool) × Unit} (h : readZ i.1 ≠ readA i.1) :
    bellVec.ofLp i = 0 := by
  rw [bellVec_apply]
  have h₀ : i ≠ ((fun _ => false), ()) := by rintro rfl; exact h rfl
  have h₁ : i ≠ ((fun _ => true), ()) := by rintro rfl; exact h rfl
  simp [h₀, h₁]

/-- After the adversary reads `y`, the environment's readout is `y` with certainty. -/
theorem branch_readZ (y : Fin 1 → Bool) :
    classicalDensityBranch (readZ ∘ Prod.fst) y
        (normalizeDensity (classicalDensityBranch (readA ∘ Prod.fst) y bellState.density)) =
      normalizeDensity (classicalDensityBranch (readA ∘ Prod.fst) y bellState.density) := by
  ext i j
  rw [classicalDensityBranch_apply]
  split_ifs with h
  · rfl
  rw [normalizeDensity_apply, Matrix.smul_apply, classicalDensityBranch_apply, bell_density]
  split_ifs with h'
  · rw [pureState_apply]
    rcases not_and_or.mp h with hi | hj
    · rw [bellVec_eq_zero (fun e => hi (e.trans h'.1)), zero_mul, smul_zero]
    · rw [bellVec_eq_zero (i := j) (fun e => hj (e.trans h'.2)), star_zero, mul_zero, smul_zero]
  · rw [smul_zero]

theorem inv_sqrt_two_mul_self : ((Real.sqrt 2 : ℂ))⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem zeros_ne_ones : (fun _ : Fin N => false) ≠ fun _ => true := fun h => by
  simpa using congrFun h ⟨0, by decide⟩

/-- The adversary's bit is uniform. -/
theorem readA_uniform :
    ((POVM.basis.measureDensity bellState.density bellState.isDensityMatrix).map
        (readA ∘ Prod.fst)).map (fun y => y 0) = Probability.PMF.uniformOfFintype Bool := by
  ext b
  rw [PMF.map_comp, map_measureDensity_basis_apply, trace_classicalDensityBranch, bell_density]
  have hterm : ∀ i : (Fin N → Bool) × Unit,
      (if ((fun y : Fin 1 → Bool => y 0) ∘ readA ∘ Prod.fst) i = b then pureState bellVec i i
        else 0) =
      (if i = ((fun _ => false), ()) then (if false = b then (1 / 2 : ℂ) else 0) else 0) +
      (if i = ((fun _ => true), ()) then (if true = b then (1 / 2 : ℂ) else 0) else 0) := by
    intro i
    by_cases h₀ : i = ((fun _ => false), ())
    · subst h₀
      simp [pureState_apply, bellVec_apply, zeros_ne_ones, inv_sqrt_two_mul_self]
    by_cases h₁ : i = ((fun _ => true), ())
    · subst h₁
      simp [pureState_apply, bellVec_apply, zeros_ne_ones.symm, inv_sqrt_two_mul_self]
    simp [pureState_apply, bellVec_apply, h₀, h₁]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  cases b <;> simp [Probability.PMF.uniformOfFintype_apply]

/-- The two readouts: the adversary's bit is uniform and the environment's equals it. -/
theorem bell_readouts (f : Bool → Bool → Bool) :
    ((bellState.measure readA).bind fun x =>
        (x.2.measure readZ).bind fun y => PMF.pure (f (y.1 0) (x.1 0), y.2)).map Prod.fst =
      (Probability.PMF.uniformOfFintype Bool).map fun b => f b b := by
  rw [DeviceState.measure_bind readA bellState
    (fun y t => (t.measure readZ).bind fun q => PMF.pure (f (q.1 0) (y 0), q.2))]
  have hpost : ∀ y (h : IsDensityMatrix
      (normalizeDensity (classicalDensityBranch (readA ∘ Prod.fst) y bellState.density))),
      (⟨normalizeDensity (classicalDensityBranch (readA ∘ Prod.fst) y bellState.density), h,
          bellState.serviceState⟩ : DeviceState N Unit Unit).measure readZ =
        PMF.pure (y, ⟨_, h, bellState.serviceState⟩) :=
    fun y _ => DeviceState.measure_eq_pure_of_branch readZ _ y (branch_readZ y)
  simp only [hpost, PMF.pure_bind]
  rw [map_fst_bindOnSupport_pure, ← readA_uniform]
  simp only [PMF.map_comp]
  rfl

/-! ### The result -/

/-- **The Bell pair's joint statistics.** The environment prepares a Bell pair and lends its second
wire to the adversary; the adversary's readout and the environment's later readout of its first
wire are equal and uniform. -/
theorem bell_law (κ : ℕ) (z : List Bool) (f : Bool → Bool → Bool) :
    qexec echoQ reader ∅ (bellEnv f) κ z =
      (Probability.PMF.uniformOfFintype Bool).map fun b => f b b := by
  rw [qexec_of_init_pure _ _ _ _ _ _ (sysState κ) rfl, run_bell, zeroExtend_basis,
    zeroIndex_zeros]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, closedHandler_measure, PMF.pure_bind]
  exact bell_readouts f

end CslibFrontierTests.Crypto.UCQuantumBell
