import GapMapsOfNamedLanguages.Article

namespace GapMapsOfNamedLanguages.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,f⟩
  exact ⟨LHom.map_constants_comp_sumInl L, fun _ => rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,g⟩
  ext n c <;> cases n <;> first | rfl | cases c⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro L
  exact (LEquiv.addEmptyConstants L Empty).left_inv⟩

end GapMapsOfNamedLanguages.Proofs
