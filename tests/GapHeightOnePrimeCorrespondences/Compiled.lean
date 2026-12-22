import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Height one primes in Dedekind domains.
Regenerate the pin with

    lake exe leanify prepare tests/GapHeightOnePrimeCorrespondences/article.tex --lean tests/GapHeightOnePrimeCorrespondences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHeightOnePrimeCorrespondences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHeightOnePrimeCorrespondences "article.tex" "fnv1a64:1a0dc8225291da6b" with GapHeightOnePrimeCorrespondences.vocabulary
