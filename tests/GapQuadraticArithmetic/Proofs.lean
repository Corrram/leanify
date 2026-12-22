import GapQuadraticArithmetic.Article

namespace GapQuadraticArithmetic.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a, ⟨h⟩, n⟩
  exact Pell.isPell_pellZd h n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨d, a⟩
  intro h; exact Zsqrtd.nonneg_muld h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨d, ⟨h⟩, ⟨hs⟩⟩
  exact Zsqrtd.toReal_injective h hs⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨d, a, b⟩
  exact map_mul Zsqrtd.normMonoidHom a b⟩

end GapQuadraticArithmetic.Proofs
