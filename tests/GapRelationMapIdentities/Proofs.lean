import GapRelationMapIdentities.Article

namespace GapRelationMapIdentities.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,r,f⟩
  exact ⟨rfl, rfl, fun e => (RelIso.relHomCongr e e).symm_apply_apply f⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,r,f⟩
  intro x
  exact ⟨rfl,rfl,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,r,s⟩
  intro h x
  rfl⟩

end GapRelationMapIdentities.Proofs
