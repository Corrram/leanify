import GapGaloisSubgroups.Article

namespace GapGaloisSubgroups.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ E _ _ _ _ K
  exact IsGalois.fixedField_fixingSubgroup K⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ E _ _ _ _ H
  exact IntermediateField.fixingSubgroup_fixedField H⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro F _ E _ _ _ _ K H h
  exact (IsGalois.intermediateFieldEquivSubgroup (F := F) (E := E)).symm_apply_eq.mpr (Eq.symm h)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro F _ E _ _ _ _ K x h
  exact IntermediateField.le_normalClosure K h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro F _ E _ _ K L h
  exact IntermediateField.LinearDisjoint.symm h⟩

end GapGaloisSubgroups.Proofs
