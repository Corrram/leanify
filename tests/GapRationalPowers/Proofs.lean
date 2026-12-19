import GapRationalPowers.Article

namespace GapRationalPowers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨q, n⟩
  exact NNRat.num_pow q n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨q, n⟩
  exact NNRat.den_pow q n⟩

end GapRationalPowers.Proofs
