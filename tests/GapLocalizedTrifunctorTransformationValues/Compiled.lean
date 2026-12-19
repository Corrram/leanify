import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a localized transformation of trifunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedTrifunctorTransformationValues/article.tex --lean tests/GapLocalizedTrifunctorTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedTrifunctorTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedTrifunctorTransformationValues "article.tex" "fnv1a64:fe0223c25a92f322" with GapLocalizedTrifunctorTransformationValues.vocabulary
