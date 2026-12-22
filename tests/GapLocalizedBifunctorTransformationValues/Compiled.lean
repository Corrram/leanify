import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a localized transformation of bifunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedBifunctorTransformationValues/article.tex --lean tests/GapLocalizedBifunctorTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedBifunctorTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedBifunctorTransformationValues "article.tex" "fnv1a64:d7dd8ab5fc0825da" with GapLocalizedBifunctorTransformationValues.vocabulary
