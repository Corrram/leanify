import GapOctahedralTriangleTransport.Article

namespace GapOctahedralTriangleTransport.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,F,u',⟨t'⟩⟩
  intro X Y Z A B D f g j w v s h b t k e l r H
  exact (H.map F).mem⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,X⟩
  intro Y Z A B D f g j w v s h b t k e l r H
  exact (Octahedron.ofIso f g j w h k r f g j w (Iso.refl X) (Iso.refl Y) (Iso.refl Z) (by simp) (by simp) v s h b t k e l r H).mem⟩

end GapOctahedralTriangleTransport.Proofs
