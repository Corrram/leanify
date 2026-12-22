import GapCochainLocalizers.Article

namespace GapCochainLocalizers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X⟩
  exact ⟨(CochainComplex.Plus.localizerMorphism V).functor.map_id X, (CochainComplex.Plus.fibrantObjectLocalizerMorphism V).functor.map_id X⟩⟩

end GapCochainLocalizers.Proofs
