import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows to the quotient of a Galois object.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisQuotientArrowValues/article.tex --lean tests/GapGaloisQuotientArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisQuotientArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisQuotientArrowValues "article.tex" "fnv1a64:afe2f26f1fd115e5" with GapGaloisQuotientArrowValues.vocabulary
