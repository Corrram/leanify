import GapCoinductionMorphisms.Article

namespace GapCoinductionMorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,H,h,φ,A,B,f,x,y⟩
  exact map_add ((Rep.coindMap φ f).hom) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,H,h,φ,A,B,f,x,y⟩
  exact map_add (Representation.coindMap φ f.hom) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,H,h,φ,A,B,f,x,y⟩
  exact map_add ((Rep.coindMap' φ f).hom) x y⟩

end GapCoinductionMorphisms.Proofs
