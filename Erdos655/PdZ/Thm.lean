module

public import Erdos655.PdZ.Assembly
public import Erdos655.PdZ.Mult
public import Erdos655.PdZ.Mono
public import Erdos655.PdZ.Param

@[expose] public section

namespace Erdos655

open PdZ2 in
/-- Pach–de Zeeuw on conics with exponent `6/5` (`HypPdZ2w`), proved: the combinatorial
assembly (`hypPdZ2w_of_geo`) applied to the conic geometry lemmas. -/
theorem thm_PdZ2w : HypPdZ2w :=
  hypPdZ2w_of_geo Conic (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩) par slope Dom Inc Xbad
    (fun _ _ _ _ => Iff.rfl) par_slope vertical_le_one curve_chains triple_mult_le_eight
    card_Xbad_le card_through_le

end Erdos655
