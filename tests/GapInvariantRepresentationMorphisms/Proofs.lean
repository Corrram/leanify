import GapInvariantRepresentationMorphisms.Article

namespace GapInvariantRepresentationMorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,B,x⟩
  exact (Representation.linHom.invariantsEquivRepHom A B).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,A,B,x⟩
  exact (Representation.linHom.invariantsEquivFDRepHom A B).apply_symm_apply x⟩

end GapInvariantRepresentationMorphisms.Proofs
