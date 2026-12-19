import GapIteratedMonoSlices.Article

namespace GapIteratedMonoSlices.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,A,f,⟨h⟩,⟨k⟩,g⟩
  exact ((MonoOver.slice (f := f) h k).unitIso.app g).hom_inv_id⟩

end GapIteratedMonoSlices.Proofs
