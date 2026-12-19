import GapVectorListConversions.Article

namespace GapVectorListConversions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,v,k⟩
  dsimp only
  rw [List.Vector.toList_take, List.Vector.toList_drop, List.take_append_drop]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,v⟩
  change (v.toList.scanl (· + ·) 0).toArray.toList = _
  simp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n,u,v⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨n,v,k,b⟩
  exact ⟨rfl,rfl⟩⟩

end GapVectorListConversions.Proofs
