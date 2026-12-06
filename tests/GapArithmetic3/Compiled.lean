import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the fields `numbers` and `arithmetic` added from the ledger of what Mathlib has (`mathlib-gap/ledger.tsv`): the integer logarithms, the primes below a number, the proper divisors, the largest prime factor, Bézout coefficients, Carmichael, weird and pseudoperfect numbers, pseudoprimes, hyperoperations, Szudzik pairing and the Lucas-Lehmer sequence.
Regenerate the pin with

    lake exe leanify prepare tests/GapArithmetic3/article.tex --lean tests/GapArithmetic3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `numbers` and `arithmetic`. (The fields are listed here, not in the article:
`lake exe leanify prepare` changes the pin only.) -/
def GapArithmetic3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "arithmetic"]

#leanify_article GapArithmetic3 "article.tex" "fnv1a64:22a08c9ff5c1a06d" with GapArithmetic3.vocabulary
