/-
Copyright (c) 2027 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Derive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sigma

/-!
# Opt-in structural and natural-number encoding policies

Open `Turing.MultiTapeTM.EncodingPolicy.Structural` with `open scoped` for framed containers,
canonical finite tables and Boolean leaves. Options use the local `encOption` convention
(`none` is empty and `some` starts with `true`). Choose `UnaryNat` or `BinaryNat` separately for
naturals. Unary dimensions pay for enumeration. A binary dimension alone does not.
-/

namespace Turing.MultiTapeTM.EncodingPolicy

namespace Structural
attribute [scoped encoding_rule] encBool encFinFn encProdFn encSumFn encProd encList encOption
  encSum encSigma
end Structural

namespace UnaryNat
attribute [scoped encoding_rule] encUnary
end UnaryNat

namespace BinaryNat
attribute [scoped encoding_rule] encNat
end BinaryNat

end Turing.MultiTapeTM.EncodingPolicy
