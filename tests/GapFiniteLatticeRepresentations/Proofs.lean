import GapFiniteLatticeRepresentations.Article

namespace GapFiniteLatticeRepresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,f,x⟩
  exact ⟨OrderIso.supIrredLowerSet.symm_apply_apply x, OrderIso.infIrredUpperSet.symm_apply_apply x⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,b,f,x⟩
  classical
  intro y
  exact ⟨OrderIso.lowerSetSupIrred.symm_apply_apply x, map_sup LatticeHom.birkhoffSet x y, map_inf LatticeHom.birkhoffFinset x y⟩⟩

end GapFiniteLatticeRepresentations.Proofs
