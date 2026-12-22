import GapFilterRealizerChanges.Article

namespace GapFilterRealizerChanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,b,e⟩
  intro i
  exact CFilter.ofEquiv_val e b.F i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨b,s⟩
  exact CFilter.mem_toFilter_sets b⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨f,s⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨f,g,b,h⟩
  subst g
  rfl⟩

end GapFilterRealizerChanges.Proofs
