import GapLocalizedPrimes.Article

namespace GapLocalizedPrimes.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, P, Q, s, a, b, i, j, p, ⟨hp⟩, ⟨hr⟩, ⟨hs⟩, ⟨ht⟩, ⟨hl⟩, ⟨hm⟩, ⟨hq⟩, ⟨hu⟩, ⟨hv⟩, ⟨hn⟩⟩
  exact (IsDedekindDomain.primesOverEquivPrimesOver (S := S) p P Q hn).bijective⟩

end GapLocalizedPrimes.Proofs
