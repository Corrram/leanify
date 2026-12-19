import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows from the identity element in a Yoneda presheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaInitialElementArrowValues/article.tex --lean tests/GapYonedaInitialElementArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaInitialElementArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaInitialElementArrowValues "article.tex" "fnv1a64:9cff22c87b5aacdb" with GapYonedaInitialElementArrowValues.vocabulary
