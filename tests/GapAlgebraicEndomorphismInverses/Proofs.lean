import GapAlgebraicEndomorphismInverses.Article

namespace GapAlgebraicEndomorphismInverses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K, ⟨k⟩, L, l, a, ⟨t⟩, ⟨h⟩, f⟩
  exact (Algebra.IsAlgebraic.algEquivEquivAlgHom K L).apply_symm_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K, k, L, l, a, ⟨h⟩, f⟩
  exact (algEquivEquivAlgHom K L).apply_symm_apply f⟩

end GapAlgebraicEndomorphismInverses.Proofs
