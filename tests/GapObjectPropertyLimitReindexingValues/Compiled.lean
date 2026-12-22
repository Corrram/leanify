import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying limit presentation after reindexing by an initial functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapObjectPropertyLimitReindexingValues/article.tex --lean tests/GapObjectPropertyLimitReindexingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapObjectPropertyLimitReindexingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapObjectPropertyLimitReindexingValues "article.tex" "fnv1a64:e523b18d7361a43f" with GapObjectPropertyLimitReindexingValues.vocabulary
