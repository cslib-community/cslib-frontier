/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.TargetGame

/-!
# Internal Pointwise Game Wrappers for Salted PEKS

Internal module defining clean `Game`-valued pointwise wrappers shared across `H2Slice`,
`HitReduction`, `BDHBounds`, `BDHStep`, `BDHPlanting`, and `Reduction` so that sibling internal
theorems stay stated at the `Game.succProbability` / `Game.advantage` level without exposing
`PMF`, `ProbComp.eval`, or `ENNReal` in public `Cslib.Crypto` signatures.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section PointwiseGames

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [DecidableEq Salt]
  [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

/-- Pointwise real PEKS game at fixed `(a, sk, r)` averaged over `O.toPMF`. -/
@[expose] public noncomputable def peksRealAt {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W) (q : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (a : Salt) (sk r : F) : Game :=
  O.toPMF.bind fun H => ProbComp.eval ((Prod.fst <$> saltedPEKSTrackLoop g forbid
    (peksRealChalTag pair g sel a sk r) a sk r B q [] none).run fun d => pure (H d))

/-- Pointwise ideal PEKS game at fixed `(a, sk, r)` averaged over `O.toPMF`. -/
@[expose] public noncomputable def peksIdealAt {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (g : G₁) (forbid : Req → W → Bool) (q : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (a : Salt) (sk r : F) : Game :=
  O.toPMF.bind fun H => ProbComp.eval ((Prod.fst <$> saltedPEKSTrackLoop g forbid
    (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W) (Tag := Tag) (Req := Req))
    a sk r B q [] none).run fun d => pure (H d))

/-- Pointwise pairing-hitting game at fixed oracle `H` and `(a, sk, r)`. -/
@[expose] public noncomputable def sliceHitAt
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W) (q : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (a : Salt) (sk r : F)
    (H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) : Game :=
  ProbComp.eval (((simulateState logHandler (saltedPEKSTrackLoop g forbid
    (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W) (Tag := Tag) (Req := Req))
    a sk r B q [] none)).run []).run fun d => pure (H d)) >>=
    fun ((_, chal), log) => match chal with
      | none => PMF.pure false
      | some req => PMF.pure (log.any fun p =>
          decide (p.1 = (a, Sum.inr (r • pair (peksH1 H a (sel req)) (sk • g)))))

/-- Pointwise pairing-hitting game at fixed `(a, sk, r)` averaged over `O.toPMF`. -/
@[expose] public noncomputable def peksHitAt {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W) (q : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (a : Salt) (sk r : F) : Game :=
  O.toPMF.bind (sliceHitAt pair g forbid sel q B a sk r)

/-- Simulator hitting game averaged over `c <- $t F` and `alpha <- uniformOracle W F`. -/
@[expose] public noncomputable def simHitGame
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (q idx1 : ℕ) : Game :=
  (PMF.uniformOfFintype F).bind fun c =>
    (uniformOracle W F).bind fun α =>
      (ProbComp.eval (saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2
        (c • g) idx1 B q [] none ⟨[], 0, none, []⟩)).map fun out =>
          match out with
          | none => false
          | some log2 => decide ((r : F) • pair (c • g) ((sk : F) • g) ∈ log2)

/-- Simulator extraction game averaged over `c`, `alpha`, and `idx2 : Fin ((q + 2) * T)`. -/
@[expose] public noncomputable def simExtractGame
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (q T : ℕ) (hT : 0 < T) (idx1 : ℕ) : Game :=
  haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
  (PMF.uniformOfFintype F).bind fun c =>
    (uniformOracle W F).bind fun α =>
      (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx2 =>
        (ProbComp.eval (saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2
          (c • g) idx1 B q [] none ⟨[], 0, none, []⟩)).map fun out =>
            match out with
            | none => false
            | some log2 => match log2[idx2.val]? with
              | none => false
              | some t => decide (t = (r : F) • pair (c • g) ((sk : F) • g))

/-- Pointwise trapdoor-free BDH target game at fixed `(a, sk, r)`. -/
@[expose] public noncomputable def bdhAt {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (q T : ℕ) (hT : 0 < T)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (a : Salt) (sk r : Fˣ) : Game :=
  haveI : Nonempty (Fin ((q + 2) * T + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
  (PMF.uniformOfFintype G₁).bind fun y =>
    O.toPMF.bind fun H0 =>
      (uniformOracle W F).bind fun α =>
        (uniformOracle W Tag).bind fun v1 =>
          (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 =>
            (PMF.uniformOfFintype (Fin ((q + 2) * T + 1))).bind fun idx1 =>
              (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx2 =>
                ProbComp.eval do
                  let out ← saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2
                    y idx1.val B q [] none ⟨[], 0, none, []⟩
                  return match out with
                    | none => false
                    | some log2 => match log2[idx2.val]? with
                      | none => false
                      | some v => decide (v = (r : F) • pair y ((sk : F) • g))

end PointwiseGames

end Cslib.Crypto.AIROM.SaltedPEKS.Internal
