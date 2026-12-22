import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an arrow from the shrunk Coyoneda embedding.
Regenerate the pin with

    lake exe leanify prepare tests/GapShrunkCoyonedaComponentValues/article.tex --lean tests/GapShrunkCoyonedaComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShrunkCoyonedaComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShrunkCoyonedaComponentValues "article.tex" "fnv1a64:8d49fcb4abba01dc" with GapShrunkCoyonedaComponentValues.vocabulary
