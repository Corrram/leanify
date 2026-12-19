import GapRelationAxioms.Article

namespace GapRelationAxioms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, M, s, r⟩ h
  exact (FirstOrder.Language.Relations.realize_reflexive (M := M) (r := r)).mp h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, M, s, r⟩ h
  exact (FirstOrder.Language.Relations.realize_irreflexive (M := M) (r := r)).mp h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L, M, s, r⟩ h
  exact (FirstOrder.Language.Relations.realize_symmetric (M := M) (r := r)).mp h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨L, M, s, r⟩ h
  exact (FirstOrder.Language.Relations.realize_antisymmetric (M := M) (r := r)).mp h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨L, M, s, r⟩ h
  exact (FirstOrder.Language.Relations.realize_transitive (M := M) (r := r)).mp h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro ⟨L, M, s, r⟩ h
  exact (FirstOrder.Language.Relations.realize_total (M := M) (r := r)).mp h⟩

end GapRelationAxioms.Proofs
