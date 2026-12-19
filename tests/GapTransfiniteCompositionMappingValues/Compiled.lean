import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping the presentation of a transfinite composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransfiniteCompositionMappingValues/article.tex --lean tests/GapTransfiniteCompositionMappingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransfiniteCompositionMappingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransfiniteCompositionMappingValues "article.tex" "fnv1a64:bcc8f9fcfb2a622d" with GapTransfiniteCompositionMappingValues.vocabulary
