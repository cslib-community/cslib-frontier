/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.Baranyai
public import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.ErdosKoRado
public import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.GreeneKleitman
public import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.HiltonMilner
public import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.Katona
public import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.LeftShifting
public import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.SkewBollobas

/-!
# Greene–Kleitman Duality, Hilton–Milner, Katona, Skew Bollobás, and Baranyai

Umbrella module re-exporting the pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`)
development of four foundational theorems of extremal poset, set-family, and hypergraph
combinatorics:

* `GreeneKleitman` (backed by `SplitFlow`): Greene–Kleitman (1976) finite poset min-max duality
  (`greene_kleitman_duality`) and Dilworth's (1950) chain-partition theorem
  (`dilworth_chainPartition_duality`), via Frank's (1980) split-DAG minimum-cost flow and potential
  proof.
* `LeftShifting` and `ErdosKoRado`: `IsTIntersecting`, `starUniformFamily`, `layerShadow`,
  left-shifting compression, coordinate splitting, and Katona's (1972) circle proof of
  Erdős–Ko–Rado (`erdos_ko_rado_card_le`).
* `HiltonMilner`: Frankl–Tokushige cross-intersecting sum bound
  (`cross_intersecting_hilton_milner`), Hilton–Milner (1967) theorem with sharp attainment
  (`hilton_milner_card_le_and_attained`), and Erdős–Ko–Rado star rigidity
  (`erdos_ko_rado_eq_iff_isStar_and_two_mul_counterexample`).
* `Katona`: Katona's (1964) exact binomial-ratio intersecting shadow theorem
  (`katona_shadow_binomial_ratio_le`, `katona_shadow_card_le`) and exact `t`-intersecting theorem
  (`katona_t_intersecting_theorem`).
* `SkewBollobas`: Frankl (1982), Füredi (1984), and Alon (1985) weighted `t`-threshold skew Bollobás
  theorem (`sum_choose_le_of_skew_card_inter_gt`, `skew_bollobas_alon_furedi_corollaries`) and
  strict skew-vs-symmetric separations (`exists_skew_not_symm_extremal_and_lym_violation`).
* `Baranyai`: Baranyai's (1975) complete uniform hypergraph `1`-factorization theorem
  (`baranyai_complete_hypergraph_factorization`).
-/

assert_not_exists Real
