import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The diagram underlying a finite transfinite composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteCompositionPresentations/article.tex --lean tests/GapFiniteCompositionPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteCompositionPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteCompositionPresentations "article.tex" "fnv1a64:30ada6cb75d5749d" with GapFiniteCompositionPresentations.vocabulary
