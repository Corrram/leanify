import GapGaloisChoiceComparisons.Article

namespace GapGaloisChoiceComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,p,B,q,f,g⟩
  intro h k x e
  exact (h.toGaloisInsertion k).choice_eq x e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,p,B,q,f,g⟩
  intro h k x e
  exact (h.toGaloisCoinsertion k).choice_eq x e⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,p,B,q,f,g⟩
  intro u l s t x e
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A,p,B,q,f,g⟩
  intro l u s t x e
  rfl⟩

end GapGaloisChoiceComparisons.Proofs
