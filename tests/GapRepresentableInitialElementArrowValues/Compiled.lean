import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows from the initial element of a representable functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentableInitialElementArrowValues/article.tex --lean tests/GapRepresentableInitialElementArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentableInitialElementArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentableInitialElementArrowValues "article.tex" "fnv1a64:ad430a13bfe321b0" with GapRepresentableInitialElementArrowValues.vocabulary
