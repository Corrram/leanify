import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): MonoidHomCompositionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidHomCompositionAssembly/article.tex --lean tests/GapMonoidHomCompositionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidHomCompositionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidHomCompositionAssembly "article.tex" "fnv1a64:a6e8a010ac5f713d" with GapMonoidHomCompositionAssembly.vocabulary
