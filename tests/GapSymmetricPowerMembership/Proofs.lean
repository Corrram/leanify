import GapSymmetricPowerMembership.Article

namespace GapSymmetricPowerMembership.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,s,m⟩
  exact Finset.mem_sym_iff⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,s⟩
  exact SymOptionSuccEquiv.decode_encode s⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n,m,k,h,e⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro l
  exact List.sym2_eq_sym_two⟩

end GapSymmetricPowerMembership.Proofs
