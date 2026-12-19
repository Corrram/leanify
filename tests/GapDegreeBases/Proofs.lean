import GapDegreeBases.Article

namespace GapDegreeBases.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, n, i, p⟩
  apply Polynomial.degreeLT.basis_repr⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, m, n, i⟩
  apply Polynomial.degreeLT.basisProd_castAdd⟩

end GapDegreeBases.Proofs
