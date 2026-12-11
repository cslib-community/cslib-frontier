/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch

/-!
# Decision Module-LWR

The decision Module Learning With Rounding (Module-LWR) games and hardness assumptions over
the negacyclic polynomial ring `R_q = ℤ_q[X] / (X^n + 1)` rounded to `R_p = ℤ_p[X] / (X^n + 1)`
([BanerjeePeikertRosen2012], Section 3, Definition 3.1, printed p. 11 / PDF p. 11).

## Main definitions

* `Cslib.Crypto.ModuleLWR.roundPolyVec`, `Cslib.Crypto.ModuleLWR.sample`: coordinatewise
  nearest-integer modulus switching and deterministic Module-LWR sample `⌊(p/q) · (A · s)⌉`.
* `Cslib.Crypto.ModuleLWR.realGame`, `Cslib.Crypto.ModuleLWR.randomGame`,
  `Cslib.Crypto.ModuleLWR.advantage`: real/random games and distinguishing advantage.
* `Cslib.Crypto.ModuleLWR.encodeSample`, `Cslib.Crypto.ModuleLWR.Input`,
  `Cslib.Crypto.ModuleLWR.encInput`, `Cslib.Crypto.ModuleLWR.Distinguisher`,
  `Cslib.Crypto.ModuleLWR.Distinguisher.IsPPT`: distinguisher encodings and uniform strict PPT
  efficiency.
* `Cslib.Crypto.DecisionModuleLWRWith`, `Cslib.Crypto.DecisionModuleLWR`: asymptotic decision
  Module-LWR assumptions for arbitrary and uniform secret distributions.

## Deviations from [BanerjeePeikertRosen2012]

* Definition 3.1 (printed p. 11 / PDF p. 11) states `decision-LWR_{n,q,p}` for vectors over `ℤ_q`
  and `decision-RLWR_{R,q,p}` for a cyclotomic ring `R`; `DecisionModuleLWRWith` and
  `DecisionModuleLWR` unify both as rank-`d` module matrices over `ℤ_q[X] / (X^n + 1)` (matching
  `DecisionModuleLWEWith` / `DecisionModuleLWE`), recovering `decision-LWR` at `n = 1` and
  `decision-RLWR` at `d = 1`.
* Parameters `m, d, n, q, p` are arbitrary schedules indexed by `κ`, and distinguishers are
  uniform classical strict PPT machines reading framed unary `κ` followed by the encoded
  sample `(A, b)`.

## References

* [A. Banerjee, C. Peikert, A. Rosen, *Pseudorandom Functions and
  Lattices*][BanerjeePeikertRosen2012], Section 3, Definition 3.1, printed p. 11 (PDF p. 11 in the
  September 29, 2011 version).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix NNReal

namespace ModuleLWR

/-- Coordinatewise nearest-integer modulus switching on a module polynomial vector. -/
@[expose] def roundPolyVec (p : ℕ) {m n q : ℕ}
    (v : Fin m → Fin n → ZMod q) : Fin m → Fin n → ZMod p :=
  fun i j => ZMod.modulusSwitch p (v i j)

/-- Deterministic Module-LWR sample `⌊(p / q) · (A · s)⌉` over `ℤ_p[X] / (X^n + 1)`. -/
@[expose] def sample (p : ℕ) {m d n q : ℕ}
    (A : Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    (s : Fin d → Fin n → ZMod q) : Fin m → Fin n → ZMod p :=
  roundPolyVec p (moduleSISMap A s)

/-- Real Module-LWR game for secret law `secretLaw`. -/
@[expose] noncomputable def realGame {m d n q : ℕ} [NeZero q] (p : ℕ)
    (secretLaw : PMF (Fin d → Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    Game :=
  secretLaw.bind fun s => ProbComp.eval do
    let A ← ProbComp.uniform (Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    D A (sample p A s)

/-- Random Module-LWR game: uniform matrix `A` over `ZMod q` and uniform `b` over `ZMod p`. -/
@[expose] noncomputable def randomGame {m d n q : ℕ} [NeZero q] (p : ℕ) [NeZero p]
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    Game :=
  ProbComp.eval do
    let A ← ProbComp.uniform (Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    D A (← ProbComp.uniform (Fin m → Fin n → ZMod p))

/-- Distinguishing advantage between the real and random Module-LWR games. -/
@[expose] noncomputable def advantage {m d n q : ℕ} [NeZero q] (p : ℕ) [NeZero p]
    (secretLaw : PMF (Fin d → Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    ℝ≥0 :=
  Game.advantage (realGame p secretLaw D) (randomGame p D)

/-- Binary sample word `(A, b)`: framed bit string of `ModuleSIS.encodeMatrix A` followed by
the flattened `ZMod p` residues of `b`. -/
@[expose] def encodeSample {m d n q p : ℕ}
    (pair : Matrix (Fin m) (Fin d) (Fin n → ZMod q) × (Fin m → Fin n → ZMod p)) :
    List Bool :=
  encProd encBits (encList encNat)
    (ModuleSIS.encodeMatrix pair.1,
      List.ofFn fun c : Fin (m * n) => (flattenPolyVec pair.2 c).val)

/-- A Module-LWR sample `(A, b)` is determined by `encodeSample (A, b)`. -/
theorem encodeSample_injective {m d n q p : ℕ} [NeZero q] [NeZero p] :
    Function.Injective (encodeSample (m := m) (d := d) (n := n) (q := q) (p := p)) := by
  rintro ⟨A, b⟩ ⟨A', b'⟩ h
  simp only [encodeSample, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, List.ofFn_inj] at h
  exact Prod.ext (ModuleSIS.encodeMatrix_injective h.1)
    (flattenPolyVec_injective (funext fun c => ZMod.val_injective _ (congrFun h.2 c)))

/-- Input of a decision Module-LWR distinguisher: `(secParam, matrix, target)`. -/
@[ext]
structure Input (m d n q p : ℕ → ℕ) where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- The public module matrix over `ZMod (q secParam)`. -/
  matrix : Matrix (Fin (m secParam)) (Fin (d secParam)) (Fin (n secParam) → ZMod (q secParam))
  /-- The rounded target vector over `ZMod (p secParam)`. -/
  target : Fin (m secParam) → Fin (n secParam) → ZMod (p secParam)

variable {m d n q p : ℕ → ℕ}

/-- The words read by a decision Module-LWR distinguisher machine: the unary security parameter and
`encodeSample (matrix, target)`. -/
@[expose] def Input.words (x : Input m d n q p) : ℕ × List Bool :=
  (x.secParam, encodeSample (x.matrix, x.target))

/-- A decision Module-LWR input is determined by its words. -/
theorem Input.words_injective [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] :
    Function.Injective (Input.words (m := m) (d := d) (n := n) (q := q) (p := p)) := by
  rintro ⟨κ, A, b⟩ ⟨κ', A', b'⟩ h
  simp only [Input.words, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (encodeSample_injective h)
  rfl

variable (m d n q p)

/-- Encoding of a decision Module-LWR input: `encUnary x.secParam` is length-delimited (`encProd`)
and `encodeSample (x.matrix, x.target)` is trailing. -/
@[expose] def encInput [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] : Input m d n q p ↪ List Bool :=
  (⟨Input.words, Input.words_injective⟩ : Input m d n q p ↪ _).trans
    (encProd encUnary encBits)

/-- A decision Module-LWR distinguisher. -/
abbrev Distinguisher : Type :=
  (κ : ℕ) → Matrix (Fin (m κ)) (Fin (d κ)) (Fin (n κ) → ZMod (q κ)) →
    (Fin (m κ) → Fin (n κ) → ZMod (p κ)) → ProbComp Bool

variable {m d n q p} in
/-- A decision Module-LWR distinguisher is uniform strict PPT on `encInput`. -/
@[expose] def Distinguisher.IsPPT [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (D : Distinguisher m d n q p) : Prop :=
  IsPPTOn (encInput m d n q p) encBool fun x => D x.secParam x.matrix x.target

end ModuleLWR

/-- Asymptotic decision Module-LWR assumption (`[BanerjeePeikertRosen2012]`, Section 3,
Definition 3.1, printed p. 11 / PDF p. 11) for secret law `secret`: every uniform classical
strict PPT distinguisher has negligible advantage between `ModuleLWR.realGame` and
`ModuleLWR.randomGame`. Generalized from vector `LWR_{n,q,p}` and ring `RLWR_{R,q,p}` to rank-`d`
modules over `ℤ_q[X] / (X^n + 1)` with arbitrary parameter schedules `m, d, n, q, p`. -/
@[expose] def DecisionModuleLWRWith (m d n q p : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))) : Prop :=
  Game.Indistinguishable
    (fun (D : ModuleLWR.Distinguisher m d n q p) κ => ModuleLWR.realGame (p κ) (secret κ) (D κ))
    (fun D κ => ModuleLWR.randomGame (p κ) (D κ)) ModuleLWR.Distinguisher.IsPPT

/-- Uniform-secret asymptotic decision Module-LWR assumption (`[BanerjeePeikertRosen2012]`,
Section 3, Definition 3.1, printed p. 11 / PDF p. 11): `DecisionModuleLWRWith` with uniform secret
over `(Fin n → ZMod q)^d`. -/
@[expose] def DecisionModuleLWR (m d n q p : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] : Prop :=
  DecisionModuleLWRWith m d n q p fun κ =>
    PMF.uniformOfFintype (Fin (d κ) → Fin (n κ) → ZMod (q κ))

end Cslib.Crypto
