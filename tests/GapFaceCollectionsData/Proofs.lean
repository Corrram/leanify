import GapFaceCollectionsData.Article

namespace GapFaceCollectionsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X K L F ⟨rfl,rfl⟩
  ext s
  simp [PreAbstractSimplicialComplex.addSingletons]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X p q rfl
  exact neg_neg p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X x y p rfl h
  classical
  by_contra hne
  have hh := congrArg (fun f : Poly X => f (fun i => if i = x then 1 else 0)) h
  change ((if x = x then 1 else 0 : ℕ) : ℤ) = ((if y = x then 1 else 0 : ℕ) : ℤ) at hh
  simp [Ne.symm hne] at hh⟩

end GapFaceCollectionsData.Proofs
