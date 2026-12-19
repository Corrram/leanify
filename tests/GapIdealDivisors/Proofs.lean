import GapIdealDivisors.Article

namespace GapIdealDivisors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, I, J, f, ⟨hd⟩, ⟨hf⟩⟩
  exact (IsDedekindDomain.idealFactorsFunOfQuotHom hf).monotone⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, ⟨h⟩, ⟨hi⟩, hn, x, hx⟩
  exact (Ideal.normalizedFactorsEquivSpanNormalizedFactors hx).bijective⟩

end GapIdealDivisors.Proofs
