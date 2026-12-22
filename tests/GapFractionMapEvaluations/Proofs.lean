import GapFractionMapEvaluations.Article

namespace GapFractionMapEvaluations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,M,f,x,b⟩
  exact LocalizedModule.map_mk M f x b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,b,x,y⟩
  exact map_add (Localization.mkAddMonoidHom b) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,f,x,v,h,y,n⟩
  exact Localization.awayLift_mk f x y v h.down n⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,S,s,a,f,x,c⟩
  exact (Localization.awayMapₐ f x).commutes c⟩

end GapFractionMapEvaluations.Proofs
