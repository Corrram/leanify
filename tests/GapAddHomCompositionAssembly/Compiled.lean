import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): AddHomCompositionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddHomCompositionAssembly/article.tex --lean tests/GapAddHomCompositionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddHomCompositionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddHomCompositionAssembly "article.tex" "fnv1a64:4d0e5ad8c11ed650" with GapAddHomCompositionAssembly.vocabulary
