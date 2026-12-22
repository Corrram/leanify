import GapMulPartialSubstitutions.Article

namespace GapMulPartialSubstitutions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X x
  rcases x with ⟨f,w⟩
  change Option.map FreeMagma.toFreeSemigroup (traverse f w) = traverse f (FreeMagma.toFreeSemigroup w)
  induction w using FreeMagma.recOnMul with
  | ih1 x =>
    change Option.map FreeMagma.toFreeSemigroup (FreeMagma.of <$> f x) = (FreeSemigroup.of <$> f x)
    cases f x <;> rfl
  | ih2 a b ha hb =>
    rw [FreeMagma.traverse_mul, map_mul, FreeSemigroup.traverse_mul, ← ha, ← hb]
    cases traverse f a <;> cases traverse f b <;> rfl⟩

end GapMulPartialSubstitutions.Proofs
