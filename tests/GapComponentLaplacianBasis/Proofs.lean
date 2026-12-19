import GapComponentLaplacianBasis.Article

namespace GapComponentLaplacianBasis.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,v,d,G,a,b,x⟩
  let := v
  let := d
  let := a
  let := b
  simp [SimpleGraph.lapMatrix_ker_basis_aux]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,v,d,G,a,b,c⟩
  let := v
  let := d
  let := a
  let := b
  simp [SimpleGraph.lapMatrix_ker_basis]⟩

end GapComponentLaplacianBasis.Proofs
