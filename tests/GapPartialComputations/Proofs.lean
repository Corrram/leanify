import GapPartialComputations.Article

namespace GapPartialComputations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro f h
  exact Partrec₂.comp₂ (f := f) (g := fun (_ : ℕ) (y : ℕ) => y) (h := fun (x : ℕ) (_ : ℕ) => x) h Computable.snd Computable.fst⟩

end GapPartialComputations.Proofs
