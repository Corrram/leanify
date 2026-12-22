import GapGaloisPairs.Article

namespace GapGaloisPairs.Proofs
open GapGaloisPairs

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ Y _ l u y ⟨h⟩; exact h.l_u_eq _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X _ Y _ l u ⟨h⟩; exact h.u_injective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X _ Y _ l u ⟨h⟩; exact h.l_surjective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X _ Y _ l u x ⟨h⟩; exact h.u_l_eq _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X _ Y _ l u ⟨h⟩; exact h.l_injective⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X _ Y _ l u ⟨h⟩; exact h.u_surjective⟩

end GapGaloisPairs.Proofs
