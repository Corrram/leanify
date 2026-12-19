import GapReesFiltrationIntersections.Article

namespace GapReesFiltrationIntersections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,I,F,f⟩
  exact F.mem_submodule f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,I,F,G⟩
  exact F.inf_submodule G⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,M,m,a,I,N,n⟩
  rfl⟩

end GapReesFiltrationIntersections.Proofs
