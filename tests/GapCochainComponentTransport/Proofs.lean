import GapCochainComponentTransport.Article

namespace GapCochainComponentTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  simp only [CochainComplex.HomComplex.Cochain.map_v, CochainComplex.HomComplex.Cochain.single_v]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  rfl⟩

end GapCochainComponentTransport.Proofs
