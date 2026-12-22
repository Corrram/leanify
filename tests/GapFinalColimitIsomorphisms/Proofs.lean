import GapFinalColimitIsomorphisms.Article

namespace GapFinalColimitIsomorphisms.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,⟨h⟩,X⟩
  exact (CategoryTheory.Functor.Final.colimitCompCoyonedaIso F X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,G,a,⟨h⟩,H⟩
  exact (Grothendieck.fiberwiseColimitMapCompEquivalence a H).hom_inv_id⟩

end GapFinalColimitIsomorphisms.Proofs
