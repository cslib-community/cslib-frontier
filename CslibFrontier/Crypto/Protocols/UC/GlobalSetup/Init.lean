/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `guc_simps`

Declares `guc_simps` for global-setup UC port views, authenticated routing, forwarding, and
quantum setup reindexing.
-/

public meta section

/-- Domain simp set for global-setup UC port views, authenticated routing, forwarding, and
quantum setup reindexing (`simp only [guc_simps]`). -/
register_simp_attr guc_simps

end
