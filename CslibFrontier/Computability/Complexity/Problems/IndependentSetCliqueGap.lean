/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.Clique

/-!
# Independent set and clique gap problems

On the yes side the optimum reaches the requested size. On the no side it is at most `s`
times the requested size, and the two thresholds must be strictly separated. In particular,
target zero is always a yes-instance.

## Main definitions

* `Cslib.Complexity.GapIndependentSet`: the independent set promise.
* `Cslib.Complexity.GapClique`: the clique promise.
-/

public section

namespace Cslib.Complexity

/-- The gap problem of **maximum independent set** with soundness `s`: on an instance `x`,
the yes-instances have an independent set of `x.m` declared vertices, and the no-instances have no
independent set of more than `s * x.m` declared vertices and require `s * x.m < x.m`. -/
@[expose] noncomputable def GapIndependentSet (s : ℝ) : PromiseProblem IndependentSetInstance :=
  PromiseProblem.gapMax (fun x => x.graph.indepNum) (fun x => x.m) (fun x => s * x.m)

/-- The gap problem of **maximum clique** with soundness `s`: on an instance `x`, the
yes-instances have a clique of `x.m` declared vertices, and the no-instances have no clique of more
than `s * x.m` declared vertices and require `s * x.m < x.m`. -/
@[expose] noncomputable def GapClique (s : ℝ) : PromiseProblem CliqueInstance :=
  PromiseProblem.gapMax (fun x => x.graph.cliqueNum) (fun x => x.m) (fun x => s * x.m)

end Cslib.Complexity
