import GapImagesOfGaloisAssembly.Article

namespace GapImagesOfGaloisAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  let _ := D.i
  let _ := D.j
  exact D.S.sub_mem (D.S.mul_mem D.y.property D.z.property) D.y.property⟩

end GapImagesOfGaloisAssembly.Proofs
