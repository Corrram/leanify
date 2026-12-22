import GapImagesOfProjectiveAssembly.Article

namespace GapImagesOfProjectiveAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.y D.z D.i D.j D.l D.a D.b⟩

end GapImagesOfProjectiveAssembly.Proofs
