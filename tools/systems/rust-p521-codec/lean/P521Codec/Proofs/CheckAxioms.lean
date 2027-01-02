/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import P521Codec.Proofs.CurveBase

/-!
# Axiom Guards for the NIST P-521 SEC 1 Codec Specifications

Intentionally a non-module file (enabled by `allowNonModules = true` in `lean/lakefile.toml`)
so `#print axioms` inspects the full transitive axiom closure across imported modules,
including private proof bodies, without emitting informational noise on a matching build.
-/

namespace P521Codec.CheckAxioms

/--
info: 'P521Codec.point_is_on_curve_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms P521Codec.point_is_on_curve_spec

/--
info: 'P521Codec.point_from_uncompressed_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms P521Codec.point_from_uncompressed_bytes_spec

/--
info: 'P521Codec.point_to_uncompressed_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms P521Codec.point_to_uncompressed_bytes_spec

/--
info: 'P521Codec.point_from_to_uncompressed_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms P521Codec.point_from_to_uncompressed_bytes

/--
info: 'P521Codec.point_to_from_uncompressed_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms P521Codec.point_to_from_uncompressed_bytes

end P521Codec.CheckAxioms
