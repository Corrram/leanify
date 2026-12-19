import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an arrow from the shrunk Yoneda embedding.
Regenerate the pin with

    lake exe leanify prepare tests/GapShrunkYonedaComponentValues/article.tex --lean tests/GapShrunkYonedaComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShrunkYonedaComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShrunkYonedaComponentValues "article.tex" "fnv1a64:1f2206c1b9b188dc" with GapShrunkYonedaComponentValues.vocabulary
