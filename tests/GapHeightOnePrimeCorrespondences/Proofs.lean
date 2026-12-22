import GapHeightOnePrimeCorrespondences.Article

namespace GapHeightOnePrimeCorrespondences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨d⟩,v⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨d⟩,a,v⟩
  exact (IsDedekindDomain.HeightOneSpectrum.equivMaximalSpectrum a.down).symm_apply_apply v⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨d⟩,S,s,⟨l⟩,e,v⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,⟨d⟩,S,s,⟨l⟩,a,⟨u⟩,v⟩
  rfl⟩

end GapHeightOnePrimeCorrespondences.Proofs
