import GapNamingTermVariables.Article

namespace GapNamingTermVariables.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,t⟩
  exact Term.constantsVarsEquiv.apply_symm_apply t⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,t⟩
  exact Term.constantsVarsEquivLeft.apply_symm_apply t⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,n,φ⟩
  exact BoundedFormula.constantsVarsEquiv.apply_symm_apply φ⟩

end GapNamingTermVariables.Proofs
