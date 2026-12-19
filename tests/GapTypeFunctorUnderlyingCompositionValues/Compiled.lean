import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying function of composition in the category of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypeFunctorUnderlyingCompositionValues/article.tex --lean tests/GapTypeFunctorUnderlyingCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypeFunctorUnderlyingCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypeFunctorUnderlyingCompositionValues "article.tex" "fnv1a64:34e6b2034e8b1573" with GapTypeFunctorUnderlyingCompositionValues.vocabulary
