import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Choice functions and group presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisRepresentatives/article.tex --lean tests/GapGaloisRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisRepresentatives "article.tex" "fnv1a64:df49140f566c469d" with GapGaloisRepresentatives.vocabulary
