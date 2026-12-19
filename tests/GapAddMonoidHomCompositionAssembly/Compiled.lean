import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): AddMonoidHomCompositionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddMonoidHomCompositionAssembly/article.tex --lean tests/GapAddMonoidHomCompositionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddMonoidHomCompositionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddMonoidHomCompositionAssembly "article.tex" "fnv1a64:7ac6d543c04d2f51" with GapAddMonoidHomCompositionAssembly.vocabulary
