import GapQuotientCoalgebraData.Article

namespace GapQuotientCoalgebraData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨F,q,X,g,x⟩ t rfl
  exact congrArg (fun y => (⟨F,q,y⟩ : QuotientCofixLayer)) (@QPF.Cofix.dest_corec F q X g x)⟩

end GapQuotientCoalgebraData.Proofs
