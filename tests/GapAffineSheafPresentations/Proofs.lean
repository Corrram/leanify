import GapAffineSheafPresentations.Article

namespace GapAffineSheafPresentations.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,M,s,t,h,k⟩
  exact (presentationTilde M s h.down t k.down).generators.epi⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,h,M,p⟩
  have := h.down
  exact (Scheme.Modules.presentationRestrict f p).generators.epi⟩

end GapAffineSheafPresentations.Proofs
