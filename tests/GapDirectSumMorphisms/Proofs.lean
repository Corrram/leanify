import GapDirectSumMorphisms.Article

namespace GapDirectSumMorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d x _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d x _ h
  change ∀ i, x.2 i = 0 at h
  change DirectSum.lmap x.2 = 0
  apply LinearMap.ext
  intro v
  apply DFinsupp.ext
  intro i
  change (x.2 i) (v i) = 0
  rw [h]
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d x _
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ d x _ h
  change ∀ i, x.2 i = 0 at h
  change DirectSum.map x.2 = 0
  apply AddMonoidHom.ext
  intro v
  apply DFinsupp.ext
  intro i
  change (x.2 i) (v i) = 0
  rw [h]
  rfl⟩

end GapDirectSumMorphisms.Proofs
