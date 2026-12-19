import GapImagesOfValuativeAdditionAssembly.Article

namespace GapImagesOfValuativeAdditionAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.a D.i D.j⟩

end GapImagesOfValuativeAdditionAssembly.Proofs
