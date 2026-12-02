/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
public import CslibFrontier.Crypto.Protocols.UC.Composition

/-!
# The classical combinators, with lending

Each combinator of the classical UC execution has the same formula on quantum machines, with the
wires lent to a port that passes through re-lent to the port it reaches.

* `QMachine.liftRight`, as `Machine.liftRight` of `UC/Linking.lean`.
* `QMachine.shareRight`, `QMachine.passRight`, `QMachine.gLiftAdversary`, as `shareRight`,
  `passRight` and `gLiftAdversary` of `UC/GlobalSetup.lean`.
* `QMachine.routeCorrupt`, `QMachine.hybridWrap`, as `routeCorrupt` and `hybridWrap` of
  `UC/Composition.lean`.

On a classical machine (`QMachine.ofMachine`), a combinator is the classical one
(`QMachine.liftRight_ofMachine`, `QMachine.routeCorrupt_ofMachine`).

## Main definitions

* `QMachine.liftRight`, `QMachine.shareRight`, `QMachine.passRight`, `QMachine.routeCorrupt`,
  `QMachine.hybridWrap`, `QMachine.gLiftAdversary`.

## Main results

* `QMachine.liftRight_ofMachine`, `QMachine.routeCorrupt_ofMachine`: on classical machines, the
  combinators are the classical ones.
* `QMachine.liftRight_handle_inl`, `QMachine.routeCorrupt_handle_inl_of_notMem`,
  `QMachine.gLiftAdversary_handle_adv` and their siblings: the combinators, call by call.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {O : Type} {ιI ιE ιL ιR : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type}
  {E : ιE → Type} {LR : ιR → Type} {R : ιR → Type}

/-! ### Linking and sharing ports -/

/-- Send the imports `R` to the right summand of `L ⊕ₒ R`, keeping their lending. -/
@[expose] def liftImports (LL : ιL → Type) (L : ιL → Type) {V : Type} :
    (q : QOp V ⊕ (Σ g : ιR, LR g ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim LL LR) (L ⊕ₒ R)) ((QPorts V LR R) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (Sum.elim LL LR) (L ⊕ₒ R)) (.inl op)
  | .inr ⟨g, e⟩ =>
      ProbOracleComp.query (spec := QPorts V (Sum.elim LL LR) (L ⊕ₒ R)) (.inr ⟨.inr g, e⟩)

namespace QMachine

/-- `Machine.liftRight`: the port `L` passes through, with the wires lent to it re-lent. -/
@[expose] def liftRight (LL : ιL → Type) (L : ιL → Type) (M : QMachine O LR R LE E) :
    QMachine O (Sum.elim LL LR) (L ⊕ₒ R) (Sum.elim LL LE) (L ⊕ₒ E) where
  State := M.State
  init := M.init
  handle
    | .inl p => StateT.lift (ProbOracleComp.query
        (spec := QPorts (O ⊕ LL p) (Sum.elim LL LR) (L ⊕ₒ R))
        (.inr ⟨.inl p, Function.Embedding.inr⟩))
    | .inr q => fun s => ProbOracleComp.simulate (liftImports LL L) ((M.handle q).run s)

/-- `shareRight` of `UC/GlobalSetup.lean`: the imports are also exported, re-lent. -/
@[expose] def shareRight (M : QMachine O LI I LE E) :
    QMachine O LI I (Sum.elim LE LI) (E ⊕ₒ I) where
  State := M.State
  init := M.init
  handle
    | .inl e => M.handle e
    | .inr i => StateT.lift (ProbOracleComp.query (spec := QPorts (O ⊕ LI i) LI I)
        (.inr ⟨i, Function.Embedding.inr⟩))

/-- `passRight` of `UC/GlobalSetup.lean`: the shared right-hand import `R` is also exported,
re-lent, without being intercepted. -/
@[expose] def passRight {LL : ιL → Type} {L : ιL → Type}
    (M : QMachine O (Sum.elim LL LR) (L ⊕ₒ R) LE E) :
    QMachine O (Sum.elim LL LR) (L ⊕ₒ R) (Sum.elim LE LR) (E ⊕ₒ R) where
  State := M.State
  init := M.init
  handle
    | .inl e => M.handle e
    | .inr i => StateT.lift (ProbOracleComp.query
        (spec := QPorts (O ⊕ LR i) (Sum.elim LL LR) (L ⊕ₒ R))
        (.inr ⟨.inr i, Function.Embedding.inr⟩))

@[simp] theorem liftRight_handle_inl (LL : ιL → Type) (L : ιL → Type) (M : QMachine O LR R LE E)
    (p : ιL) (s : (M.liftRight LL L).State) :
    ((M.liftRight LL L).handle (.inl p)).run s = (fun a => (a, s)) <$> ProbOracleComp.query
      (spec := QPorts (O ⊕ Sum.elim LL LE (.inl p)) (Sum.elim LL LR) (L ⊕ₒ R))
      (.inr ⟨.inl p, Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

@[simp] theorem liftRight_handle_inr (LL : ιL → Type) (L : ιL → Type) (M : QMachine O LR R LE E)
    (q : ιE) (s : (M.liftRight LL L).State) :
    ((M.liftRight LL L).handle (.inr q)).run s =
      ProbOracleComp.simulate (liftImports LL L) ((M.handle q).run s) :=
  rfl

@[simp] theorem shareRight_handle_inl (M : QMachine O LI I LE E) (q : ιE) :
    M.shareRight.handle (.inl q) = M.handle q :=
  rfl

@[simp] theorem shareRight_handle_inr (M : QMachine O LI I LE E) (i : ιI)
    (s : M.shareRight.State) :
    (M.shareRight.handle (.inr i)).run s = (fun a => (a, s)) <$>
      ProbOracleComp.query (spec := QPorts (O ⊕ Sum.elim LE LI (.inr i)) LI I)
        (.inr ⟨i, Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

end QMachine

@[simp] theorem liftImports_inl (LL : ιL → Type) (L : ιL → Type) {V : Type} (op : QOp V) :
    liftImports (LR := LR) (R := R) LL L (.inl op) =
      ProbOracleComp.query (spec := QPorts V (Sum.elim LL LR) (L ⊕ₒ R)) (.inl op) :=
  rfl

@[simp] theorem liftImports_inr (LL : ιL → Type) (L : ιL → Type) {V : Type} (g : ιR)
    (e : LR g ↪ V) :
    liftImports (R := R) LL L (.inr ⟨g, e⟩) =
      ProbOracleComp.query (spec := QPorts V (Sum.elim LL LR) (L ⊕ₒ R)) (.inr ⟨.inr g, e⟩) :=
  rfl

/-! ### Corruption routing and hybrids -/

section UC

variable {n : ℕ} {In Out NetQ NetR : Type} {LP : Fin n × In → Type} {LN : NetQ → Type}

/-- `routeCorrupt` of `UC/Composition.lean`: the routed network port lends, for a corrupted
party's input, what that party's port lends. -/
@[expose] def QMachine.routeCorrupt (C : Finset (Fin n))
    (P : QMachine O LI I (Sum.elim LP LN) (protocolSpec n In Out NetQ NetR)) :
    QMachine O LI I (Sum.elim LP (Sum.elim LP LN))
      (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) where
  State := P.State
  init := P.init
  handle
    | .inl (i, x) => if i ∈ C then pure none else P.handle (.inl (i, x))
    | .inr (.inl (i, x)) =>
        if i ∈ C then
          (Sum.inl <$> P.handle (.inl (i, x)) :
            StateT P.State (ProbOracleComp (QPorts (O ⊕ LP (i, x)) LI I)) (RoutedNetR Out NetR))
        else pure (.inl none)
    | .inr (.inr q) =>
        (Sum.inr <$> P.handle (.inr q) :
          StateT P.State (ProbOracleComp (QPorts (O ⊕ LN q) LI I)) (RoutedNetR Out NetR))

section RouteCorrupt

variable (C : Finset (Fin n))
  (P : QMachine O LI I (Sum.elim LP LN) (protocolSpec n In Out NetQ NetR))

/-- An honest party's input reaches the protocol. -/
@[simp] theorem QMachine.routeCorrupt_handle_inl_of_notMem {i : Fin n} (hi : i ∉ C) (x : In) :
    (P.routeCorrupt C).handle (.inl (i, x)) = P.handle (.inl (i, x)) := by
  simp only [QMachine.routeCorrupt, hi, ↓reduceIte]
  rfl

/-- A corrupted party's input is refused: the adversary speaks for that party. -/
@[simp] theorem QMachine.routeCorrupt_handle_inl_of_mem {i : Fin n} (hi : i ∈ C) (x : In) :
    (P.routeCorrupt C).handle (.inl (i, x)) = pure none := by
  simp only [QMachine.routeCorrupt, hi, ↓reduceIte]
  rfl

/-- The adversary's input for a corrupted party reaches the protocol, with its lending. -/
@[simp] theorem QMachine.routeCorrupt_handle_inr_inl_of_mem {i : Fin n} (hi : i ∈ C) (x : In) :
    (P.routeCorrupt C).handle (.inr (.inl (i, x))) =
      (Sum.inl <$> P.handle (.inl (i, x)) :
        StateT P.State (ProbOracleComp (QPorts (O ⊕ LP (i, x)) LI I)) (RoutedNetR Out NetR)) := by
  simp only [QMachine.routeCorrupt, hi, ↓reduceIte]
  rfl

/-- The adversary's input for an honest party is refused. -/
@[simp] theorem QMachine.routeCorrupt_handle_inr_inl_of_notMem {i : Fin n} (hi : i ∉ C)
    (x : In) : (P.routeCorrupt C).handle (.inr (.inl (i, x))) = pure (.inl none) := by
  simp only [QMachine.routeCorrupt, hi, ↓reduceIte]
  rfl

/-- A network call reaches the protocol's network port, with its lending. -/
@[simp] theorem QMachine.routeCorrupt_handle_inr_inr (q : NetQ) :
    (P.routeCorrupt C).handle (.inr (.inr q)) =
      (Sum.inr <$> P.handle (.inr q) :
        StateT P.State (ProbOracleComp (QPorts (O ⊕ LN q) LI I)) (RoutedNetR Out NetR)) :=
  rfl

end RouteCorrupt

variable {SubIn SubOut NQ NR : Type} {LS : Fin n × SubIn → Type} {LNQ : NQ → Type}

/-- `liftParty` of `UC/Composition.lean`: the subroutine's party port, among the ports of a
protocol, keeping its lending. -/
@[expose] def liftSub {V : Type} :
    (q : QOp V ⊕ (Σ g : Fin n × SubIn, LS g ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR))
        ((QPorts V LS (partySpec n SubIn SubOut)) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR)) (.inl op)
  | .inr ⟨g, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR)) (.inr ⟨.inl g, e⟩)

/-- `hybridWrap` of `UC/Composition.lean`: the hybrid protocol's subroutine calls go to the party
port of an imported protocol, whose network port is exposed beside the hybrid protocol's own,
re-lent. -/
@[expose] def QMachine.hybridWrap
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) :
    QMachine O (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR)
      (Sum.elim LP (Sum.elim LN LNQ)) (protocolSpec n In Out (NetQ ⊕ NQ) (NetR ⊕ NR)) where
  State := M.State
  init := M.init
  handle
    | .inl p => fun s => ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := NR))
        ((M.handle (.inl p)).run s)
    | .inr (.inl q) => fun s => ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := NR))
        (((Sum.inl <$> M.handle (.inr q) :
          StateT M.State (ProbOracleComp (QPorts (O ⊕ LN q) LS (partySpec n SubIn SubOut)))
            (NetR ⊕ NR))).run s)
    | .inr (.inr q) => StateT.lift (Sum.inr <$> ProbOracleComp.query
        (spec := QPorts (O ⊕ LNQ q) (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR))
        (.inr ⟨.inr q, Function.Embedding.inr⟩))

end UC

/-! ### Global setups -/

section Global

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG : Type} {LG : ιG → Type}
  {GSpec : ιG → Type} {V : Type} {LP : Fin n × In → Type} {LN : NetQ → Type} {LAdv : AdvQ → Type}

/-- `liftNetWithG` of `UC/GlobalSetup.lean`, for the imports of an adversary: the network port
goes to the protocol's network port, the global port stays direct, both keeping their lending. -/
@[expose] def liftNetImportsWithG :
    (q : QOp V ⊕ (Σ j : NetQ ⊕ ιG, Sum.elim LN LG j ↪ V)) →
      ProbOracleComp
        (QPorts V (Sum.elim (Sum.elim LP LN) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        ((QPorts V (Sum.elim LN LG) (netSpec NetQ NetR ⊕ₒ GSpec)) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inl op)
  | .inr ⟨.inl nq, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inr ⟨.inl (.inr nq), e⟩)
  | .inr ⟨.inr g, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inr ⟨.inr g, e⟩)

/-- `gLiftAdversary` of `UC/GlobalSetup.lean`: the party port and the global port pass by the
adversary, re-lent. -/
@[expose] def QMachine.gLiftAdversary
    (A : QMachine O (Sum.elim LN LG) (netSpec NetQ NetR ⊕ₒ GSpec) LAdv (netSpec AdvQ AdvR)) :
    QMachine O (Sum.elim (Sum.elim LP LN) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)
      (Sum.elim (Sum.elim LP LAdv) LG) (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) where
  State := A.State
  init := A.init
  handle
    | .inl (.inl p) => StateT.lift (ProbOracleComp.query
        (spec := QPorts (O ⊕ LP p) (Sum.elim (Sum.elim LP LN) LG)
          (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inl (.inl p), Function.Embedding.inr⟩))
    | .inl (.inr q) => fun s =>
        ProbOracleComp.simulate (liftNetImportsWithG (LP := LP) (In := In) (Out := Out) (n := n))
          ((A.handle q).run s)
    | .inr g => StateT.lift (ProbOracleComp.query
        (spec := QPorts (O ⊕ LG g) (Sum.elim (Sum.elim LP LN) LG)
          (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inr g, Function.Embedding.inr⟩))

@[simp] theorem liftNetImportsWithG_inl (op : QOp V) :
    liftNetImportsWithG (n := n) (In := In) (Out := Out) (LP := LP) (LN := LN) (LG := LG)
        (NetR := NetR) (GSpec := GSpec) (.inl op) =
      ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inl op) :=
  rfl

@[simp] theorem liftNetImportsWithG_net (nq : NetQ) (e : LN nq ↪ V) :
    liftNetImportsWithG (n := n) (In := In) (Out := Out) (LP := LP) (LG := LG) (NetR := NetR)
        (GSpec := GSpec) (.inr ⟨.inl nq, e⟩) =
      ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inr ⟨.inl (.inr nq), e⟩) :=
  rfl

@[simp] theorem liftNetImportsWithG_setup (g : ιG) (e : LG g ↪ V) :
    liftNetImportsWithG (n := n) (In := In) (Out := Out) (LP := LP) (LN := LN) (NetR := NetR)
        (GSpec := GSpec) (.inr ⟨.inr g, e⟩) =
      ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inr ⟨.inr g, e⟩) :=
  rfl

namespace QMachine

variable (A : QMachine O (Sum.elim LN LG) (netSpec NetQ NetR ⊕ₒ GSpec) LAdv (netSpec AdvQ AdvR))

/-- A party call passes by the adversary, re-lent. -/
@[simp] theorem gLiftAdversary_handle_party (p : Fin n × In)
    (s : (A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).State) :
    ((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).handle (.inl (.inl p))).run s =
      (fun a => (a, s)) <$> ProbOracleComp.query
        (spec := QPorts (O ⊕ Sum.elim (Sum.elim LP LAdv) LG (.inl (.inl p)))
          (Sum.elim (Sum.elim LP LN) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inl (.inl p), Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

/-- An adversary activation runs the adversary, its network calls going to the protocol's network
port and its calls of the setup to the setup. -/
@[simp] theorem gLiftAdversary_handle_adv (q : AdvQ)
    (s : (A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).State) :
    ((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).handle (.inl (.inr q))).run s =
      ProbOracleComp.simulate (liftNetImportsWithG (LP := LP) (In := In) (Out := Out) (n := n))
        ((A.handle q).run s) :=
  rfl

/-- A call of the setup passes by the adversary, re-lent. -/
@[simp] theorem gLiftAdversary_handle_setup (g : ιG)
    (s : (A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).State) :
    ((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).handle (.inr g)).run s =
      (fun a => (a, s)) <$> ProbOracleComp.query
        (spec := QPorts (O ⊕ Sum.elim (Sum.elim LP LAdv) LG (.inr g))
          (Sum.elim (Sum.elim LP LN) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inr g, Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

end QMachine

end Global

/-! ### Classical machines -/

/-- `StateT.run_map` over any interface. -/
private theorem stateT_run_map {ι σ α β : Type} {spec : ι → Type} (f : α → β)
    (x : StateT σ (ProbOracleComp spec) α) (s : σ) :
    (f <$> x).run s = (fun p => (f p.1, p.2)) <$> x.run s :=
  StateT.run_map f x s

/-- `Machine.liftRightProgram` is the substitution sending each call to the right summand. -/
theorem liftRightProgram_eq_simulate {β : Type} (L : ιL → Type) (p : ProbOracleComp R β) :
    Machine.liftRightProgram L p =
      ProbOracleComp.simulate (fun q => ProbOracleComp.query (spec := L ⊕ₒ R) (.inr q)) p := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ih]
  | query_bind q cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ih]

namespace QMachine

/-- `QMachine.liftRight` of a classical machine is the classical `Machine.liftRight`. -/
theorem liftRight_ofMachine (LL L : ιL → Type) [∀ p, IsEmpty (LL p)] [∀ r, IsEmpty (LR r)]
    (M : Machine R E) :
    (ofMachine LR LE M).liftRight LL L =
      ofMachine (Sum.elim LL LR) (Sum.elim LL LE) (Machine.liftRight L M) := by
  change QMachine.mk M.State M.init _ = QMachine.mk M.State M.init _
  congr 1
  funext q s
  rcases q with p | q
  · exact (bind_query_eq_liftC _ _ _).trans rfl
  · refine (ProbOracleComp.simulate_simulate _ _ _).trans (Eq.trans ?_
      ((ProbOracleComp.simulate_simulate _ _ _).symm.trans
        (congrArg (ProbOracleComp.simulate _) (liftRightProgram_eq_simulate L _).symm)))
    exact congrArg (fun h => ProbOracleComp.simulate h _) (funext fun i =>
      (ProbOracleComp.simulate_query (liftImports LL L) _).trans
        (ProbOracleComp.simulate_query
          (liftC (V := Empty ⊕ LE q) (L := Sum.elim LL LR) (Q := L ⊕ₒ R)) (Sum.inr i)).symm)

/-- `QMachine.routeCorrupt` of a classical machine is the classical `routeCorrupt`. -/
theorem routeCorrupt_ofMachine {n : ℕ} {In Out NetQ NetR : Type} {LP : Fin n × In → Type}
    {LN : NetQ → Type} [∀ i, IsEmpty (LI i)] (C : Finset (Fin n))
    (P : Machine I (protocolSpec n In Out NetQ NetR)) :
    (ofMachine LI (Sum.elim LP LN) P).routeCorrupt C =
      ofMachine LI (Sum.elim LP (Sum.elim LP LN)) (UC.routeCorrupt C P) := by
  change QMachine.mk P.State P.init _ = QMachine.mk P.State P.init _
  congr 1
  funext q s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · by_cases hi : i ∈ C <;> simp only [UC.routeCorrupt, hi, ↓reduceIte] <;> rfl
  · by_cases hi : i ∈ C <;> simp only [UC.routeCorrupt, routeNet, hi, ↓reduceIte]
    · exact (stateT_run_map _ _ _).trans ((ProbOracleComp.simulate_map _ _ _).symm.trans
        (congrArg (ProbOracleComp.simulate _) (stateT_run_map _ _ _).symm))
    · rfl
  · exact (stateT_run_map _ _ _).trans ((ProbOracleComp.simulate_map _ _ _).symm.trans
      (congrArg (ProbOracleComp.simulate _) (stateT_run_map _ _ _).symm))

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
