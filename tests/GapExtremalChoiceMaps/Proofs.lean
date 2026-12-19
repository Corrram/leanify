import GapExtremalChoiceMaps.Article

namespace GapExtremalChoiceMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,x⟩
  exact ⟨WithBot.giUnbotDBot.choice_eq _ _, WithTop.giUntopDTop.choice_eq _ _⟩⟩

end GapExtremalChoiceMaps.Proofs
