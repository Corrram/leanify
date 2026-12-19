import GapComposedDegreeCoproducts.Article

namespace GapComposedDegreeCoproducts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,f,⟨h⟩,g,⟨w⟩,k⟩
  exact (X.isColimitCofanMapObjComp f g (g ∘ f) (fun _ => rfl) k (fun j _ => X.cofanMapObj f j) (fun j _ => X.isColimitCofanMapObj f j) ((X.mapObj f).cofanMapObj g k) ((X.mapObj f).isColimitCofanMapObj g k)).desc_self⟩

end GapComposedDegreeCoproducts.Proofs
