import GapSchreierGraphWords.Article

namespace GapSchreierGraphWords.Proofs
open Leanify.Types Quiver

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,V,a,S,u,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,S,u,p,q⟩
  let := g
  exact SchreierGraph.evalWord_append u p q⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,g,V,a,S,u,x,w⟩
  let := g
  let := a
  have aux : ∀ {i j : Symmetrify (SchreierGraph V u)} (p : Path i j), p.end = j := by
    intro i j p
    cases p <;> rfl
  exact aux (SchreierGraph.pathFromWord u x w)⟩

end GapSchreierGraphWords.Proofs
