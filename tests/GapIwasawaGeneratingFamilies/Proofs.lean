import GapIwasawaGeneratingFamilies.Article

namespace GapIwasawaGeneratingFamilies.Proofs
open Leanify.Types
open Function
open scoped Classical

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,f,d,x⟩
  dsimp only
  rw [(Equiv.Perm.iwasawaStructure_two (α := A)).is_generator]
  exact Subgroup.mem_top x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,f,d,x⟩
  dsimp only
  rw [(alternatingGroup.iwasawaStructure_three (α := A)).is_generator]
  exact Subgroup.mem_top x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,f,d,h,x⟩
  dsimp only
  rw [(alternatingGroup.iwasawaStructure_four (α := A) h.down).is_generator]
  exact Subgroup.mem_top x⟩

end GapIwasawaGeneratingFamilies.Proofs
