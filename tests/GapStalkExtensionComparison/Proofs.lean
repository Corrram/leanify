import GapStalkExtensionComparison.Article

namespace GapStalkExtensionComparison.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  exact congrArg (fun y => (⟨_,_,y⟩ : Leanify.Types.ArrowsOf C)) (HomologicalComplex.extendSingleIso_hom_f (ComplexShape.embeddingUpIntGE x.2.1) x.1 x.2.2 _ rfl)⟩

end GapStalkExtensionComparison.Proofs
