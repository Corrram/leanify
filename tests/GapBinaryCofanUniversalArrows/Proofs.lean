import GapBinaryCofanUniversalArrows.Article

namespace GapBinaryCofanUniversalArrows.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,t,h,s⟩
  exact congrArg (fun u : IsColimit t => u.desc s) (Subsingleton.elim _ h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,t,h,s⟩
  rfl⟩

end GapBinaryCofanUniversalArrows.Proofs
