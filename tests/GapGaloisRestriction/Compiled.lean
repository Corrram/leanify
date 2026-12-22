import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting maps to integral closures.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisRestriction/article.tex --lean tests/GapGaloisRestriction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisRestriction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisRestriction "article.tex" "fnv1a64:c838cf5dca969cd7" with GapGaloisRestriction.vocabulary
