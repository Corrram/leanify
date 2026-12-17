import GapSingletonStructuresData.Article

namespace GapSingletonStructuresData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X u x
  exact u.uniq x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X w r h
  have he : r = w.rel := funext fun a => funext fun b => propext (h a b)
  subst r
  exact w.wf⟩

end GapSingletonStructuresData.Proofs
