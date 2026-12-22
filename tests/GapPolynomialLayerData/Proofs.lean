import GapPolynomialLayerData.Article

namespace GapPolynomialLayerData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X A f h
  have e : f = id := funext h
  subst f
  rfl⟩

end GapPolynomialLayerData.Proofs
