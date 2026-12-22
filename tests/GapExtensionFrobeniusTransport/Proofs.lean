import GapExtensionFrobeniusTransport.Article

namespace GapExtensionFrobeniusTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ _ E _ _ _ x
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let _ : NeZero (Module.finrank F E) := ⟨Module.finrank_pos.ne'⟩
  let e := FiniteField.algEquivExtension F (ringChar F) (Module.finrank F E) E rfl
  change e.symm (FiniteField.Extension.frob F (ringChar F) (Module.finrank F E) (e (x.1 x.2))) = x.1 (x.2 ^ Nat.card F)
  rw [FiniteField.Extension.frob_apply, map_pow, e.symm_apply_apply, map_pow]⟩

end GapExtensionFrobeniusTransport.Proofs
