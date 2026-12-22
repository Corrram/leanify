import GapKrullBasisAndSplittingMaps.Article

namespace GapKrullBasisAndSplittingMaps.Proofs
open Leanify.Types
open Polynomial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,L,l,b,⟨U,h⟩⟩
  obtain ⟨H,_,rfl⟩ := (mem_galBasis_iff K L U).mp h
  exact H.one_mem⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,S,x⟩
  exact (AlgebraicClosure.toSplittingField S).commutes x⟩

end GapKrullBasisAndSplittingMaps.Proofs
