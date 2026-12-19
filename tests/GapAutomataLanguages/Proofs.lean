import GapAutomataLanguages.Article

namespace GapAutomataLanguages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, S, M⟩
  exact congrArg (fun L => (⟨A, L⟩ : AutomatonLanguage)) M.toDFA_correct⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, L⟩
  exact congrArg (fun K => (⟨A, K⟩ : AutomatonLanguage)) L.accepts_toDFA⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A, S, T, M, N⟩
  exact congrArg (fun L => (⟨A, L⟩ : AutomatonLanguage)) (DFA.accepts_union M N)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A, S, T, M, N⟩
  exact congrArg (fun L => (⟨A, L⟩ : AutomatonLanguage)) (DFA.accepts_inter M N)⟩

end GapAutomataLanguages.Proofs
