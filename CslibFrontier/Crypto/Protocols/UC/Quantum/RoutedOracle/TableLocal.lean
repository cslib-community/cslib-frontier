/-
Copyright (c) 2026 Peter Rindal, Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal, Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Basic
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleHistory.AdaptivePair
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.LocalQuery

/-!
# Table-side query locality for hosted `TableRO` runs

Hosting an adaptive quantum caller with port budget at most `q` on `RoutedOracle.TableRO`
produces an `OracleHistory.TableLocal` family of closed programs indexed by the oracle table.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.tableLocal_runFrom_tableRO`: hosting a
  `q`-bounded caller on `TableRO` produces a `TableLocal` family of table-indexed programs.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

open Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle OracleHistory

/-- Hosting a caller of port budget at most `q` on `TableRO` produces a `TableLocal` family. -/
theorem tableLocal_runFrom_tableRO {X : Type} [Fintype X] [DecidableEq X]
    {A : X → Type} [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
    {n a : ℕ} (addr : (Fin a → Bool) → Option X) (enc : (x : X) → A x ↪ (Fin n → Bool))
    {WZ β : Type} [Wires WZ] (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts WZ (Port.Lend (X := X) a n) (Port.Reply A)) β)
    {q : ℕ} (hZ : OracleComp.IsCostBounded (portCost fun _ => 1) Z q) :
    OracleHistory.TableLocal Ref q
      (fun T => Prod.fst <$> ((TableRO A addr enc).host WZ).runFrom Z T) := by
  induction hZ with
  | pure b _ =>
    exact .pure b
  | liftBind qq cont m _ ih =>
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨p, l⟩)
    · exact .sample k
        (fun T i => Prod.fst <$> ((TableRO A addr enc).host WZ).runFrom (cont i) T)
        ih
    · exact .same (w.trans Function.Embedding.inl) U
        (fun T _ => Prod.fst <$> ((TableRO A addr enc).host WZ).runFrom (cont ()) T)
        (ih ())
    · exact .measure (w.trans Function.Embedding.inl)
        (fun T x => Prod.fst <$> ((TableRO A addr enc).host WZ).runFrom (cont x) T)
        ih
    · cases p with
      | query S =>
        have hloc := PurifiedOracle.isLocalKraus_xorGate_decode (V := A)
          (routedAddr addr S) (fun x v => enc x v) (fun _ _ => false)
          (fun T => typedTableAnswer enc (routedAddr addr S) T)
          (fun _ _ => rfl)
        exact OracleHistory.TableLocal.queryGate
          (Function.Embedding.inr.trans (resolve l))
          (fun T => xorGate (typedTableAnswer enc (routedAddr addr S) T))
          hloc
          (cont := fun T _ =>
            Prod.fst <$> ((TableRO A addr enc).host WZ).runFrom (cont ()) T)
          (ih ())
      | read x =>
        exact .read x
          (fun v T => Prod.fst <$> ((TableRO A addr enc).host WZ).runFrom (cont v) T)
          ih

end Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle
