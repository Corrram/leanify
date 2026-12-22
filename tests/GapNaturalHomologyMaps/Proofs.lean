import GapNaturalHomologyMaps.Article

namespace GapNaturalHomologyMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, X⟩
  intro Y f i
  exact ((HomologicalComplex.natTransHomologyπ V c i).naturality f).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, X⟩
  intro Y f i
  exact ((HomologicalComplex.natTransHomologyι V c i).naturality f).symm⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X⟩
  intro i j k h l
  exact (HomologicalComplex.isoSc' X i j k h l).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, I, c, X⟩
  intro F b d
  exact (F.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism c).functor.map_id X⟩

end GapNaturalHomologyMaps.Proofs
