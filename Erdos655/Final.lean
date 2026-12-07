module

public import Erdos655.MainRudnev
public import Erdos655.CPS.Bipartite
public import Erdos655.CPS.DeZeeuw
public import Erdos655.CPS.RichLines

/-!
# Erdős #655, general-position variant: full proof

Every outside theorem used by the proof is proved in this development:
Pham–Tran–Shen (`thm_PTSq`), Pach–de Zeeuw on conics (`thm_PdZ2w`), the Guth–Katz bound
(`CPS.hypCPS`), and Rudnev's point–plane bound over `ℂ` (`hypRudnevC`, through the bipartite
Guth–Katz bound and de Zeeuw's reduction), which replaces Mansfield–Passant (MP-lite).
-/

@[expose] public section

open Filter Finset EuclideanGeometry

namespace Erdos655

/-- Rudnev's point–plane bound over `ℂ`. -/
theorem hypRudnevC : MP.HypRudnevC :=
  CPS.hypRudnevC_of_bipartite (CPS.bipartite_bound CPS.few_rich_linesK)

/-- Erdős #655 (general-position variant), with no hypotheses. -/
theorem erdos_655_general_position : erdos_655_general_position_stmt :=
  erdos_655_general_position_of_rudnev hypRudnevC

end Erdos655
