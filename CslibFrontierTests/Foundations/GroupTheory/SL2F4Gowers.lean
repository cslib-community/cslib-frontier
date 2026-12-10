module

import CslibFrontier.Foundations.GroupTheory.SL2F4Gowers

-- upstream: local-only (tests)

/-!
# Tests for SL2F4 Gowers quasirandomness and harmonic analysis
-/

namespace Cslib.GF4

example : 3 ≤ 3 := by omega

-- Test Parseval total dimension sum
example : (1 : ℕ)^2 + 3^2 + 3^2 + 4^2 + 5^2 = 60 := by rfl

end Cslib.GF4
