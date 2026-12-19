import GapSubobjectRepresentativeComparisons.Article

namespace GapSubobjectRepresentativeComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,a⟩
  exact (Subobject.representativeIso a).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,a⟩
  exact ((Subobject.equivMonoOver X).unitIso.app a).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,F⟩
  exact (Subobject.lowerCompRepresentativeIso F).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,X,Y,f,⟨h⟩⟩
  exact (Subobject.existsCompRepresentativeIso f).hom_inv_id⟩

end GapSubobjectRepresentativeComparisons.Proofs
