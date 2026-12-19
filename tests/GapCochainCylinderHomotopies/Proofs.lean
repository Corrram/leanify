import GapCochainCylinderHomotopies.Article

namespace GapCochainCylinderHomotopies.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex.cylinder

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,K,⟨w⟩⟩
  exact (HomologicalComplex.cylinder.πCompι₀Homotopy K (fun j => ⟨j-1, by simp⟩)).zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨h⟩,K,⟨w⟩⟩
  exact (HomologicalComplex.cylinder.homotopy₀₁ K (fun j => ⟨j-1, by simp⟩)).zero⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,⟨h⟩,K,⟨w⟩⟩
  exact (HomologicalComplex.cylinder.πCompι₀Homotopy.nullHomotopy K).zero⟩

end GapCochainCylinderHomotopies.Proofs
