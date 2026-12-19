import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial representatives of elements in a presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentationSectionEvaluation/article.tex --lean tests/GapPresentationSectionEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentationSectionEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentationSectionEvaluation "article.tex" "fnv1a64:b54dc3eadd6d6a08" with GapPresentationSectionEvaluation.vocabulary
