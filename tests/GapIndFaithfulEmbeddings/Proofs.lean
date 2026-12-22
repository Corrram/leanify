import GapIndFaithfulEmbeddings.Article

namespace GapIndFaithfulEmbeddings.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f⟩
  exact (Ind.inclusion.fullyFaithful (C := C)).preimage_map f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f⟩
  exact (Ind.yoneda.fullyFaithful (C := C)).preimage_map f⟩

end GapIndFaithfulEmbeddings.Proofs
