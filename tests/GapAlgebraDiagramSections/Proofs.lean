import GapAlgebraDiagramSections.Article

namespace GapAlgebraDiagramSections.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,J,j,F,x⟩
  exact (AlgCat.sectionsSubalgebra F).algebraMap_mem x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,J,j,F,i,x⟩
  exact (AlgCat.limitπAlgHom F i).commutes x⟩

end GapAlgebraDiagramSections.Proofs
