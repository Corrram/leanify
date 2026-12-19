import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse correspondence for a corepresentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapCorepresentationInverseImage/article.tex --lean tests/GapCorepresentationInverseImage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCorepresentationInverseImage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCorepresentationInverseImage "article.tex" "fnv1a64:632f3333ea7fd193" with GapCorepresentationInverseImage.vocabulary
