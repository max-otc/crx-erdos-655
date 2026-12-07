module

public import Erdos655.CPS.RichLines
public import Erdos655.CPS.Thm

@[expose] public section

/-!
# CPS: `HypCPS`

`hypCPS`: Cardinal–Payne–Solomon Theorem 3.4 (`HypCPS`), from L13 (`hypCPS_of_L10`, Thm.lean)
and the key lemma L10 (`few_rich_lines`, RichLines.lean).
-/

namespace Erdos655.CPS

/-- **`HypCPS`** (Cardinal–Payne–Solomon Theorem 3.4), unconditional. -/
theorem hypCPS : HypCPS := hypCPS_of_L10 few_rich_lines

end Erdos655.CPS
