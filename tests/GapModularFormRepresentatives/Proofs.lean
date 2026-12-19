import GapModularFormRepresentatives.Article

namespace GapModularFormRepresentatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨k,f,g,hg⟩
  ext z
  exact congrFun hg z⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨k,f,g,hg⟩
  ext z
  exact congrFun hg z⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨k,f,g,hg⟩
  ext z
  exact congrFun hg z⟩

end GapModularFormRepresentatives.Proofs
