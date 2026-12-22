import GapGoursatFactors.Article

namespace GapGoursatFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ H _ D h
  exact isNormalIn_univ.mpr ⟨D.goursatFst,Subgroup.normal_goursatFst h.1,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ H _ D h
  exact isNormalIn_univ.mpr ⟨D.goursatSnd,Subgroup.normal_goursatSnd h.2,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ H _ D h
  exact ⟨D.goursatFst,rfl,AddSubgroup.normal_goursatFst h.1⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ H _ D h
  exact ⟨D.goursatSnd,rfl,AddSubgroup.normal_goursatSnd h.2⟩⟩

end GapGoursatFactors.Proofs
