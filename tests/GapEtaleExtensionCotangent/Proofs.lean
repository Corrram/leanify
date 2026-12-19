import GapEtaleExtensionCotangent.Article

namespace GapEtaleExtensionCotangent.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,P,Q,f,h,x⟩
  exact (Algebra.Extension.tensorCotangentSpaceOfFormallyEtale f h.down).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,P,Q,f,j,h,k,x⟩
  exact (Algebra.Extension.tensorCotangent f h.down k.down).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,P,Q,f,j,h,k,⟨u⟩,v,x⟩
  exact (Algebra.Extension.tensorH1CotangentOfFormallyEtale f h.down v.down k.down).apply_symm_apply x⟩

end GapEtaleExtensionCotangent.Proofs
