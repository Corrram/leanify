import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Directed chains of structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectedLanguageChains/article.tex --lean tests/GapDirectedLanguageChains/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectedLanguageChains.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectedLanguageChains "article.tex" "fnv1a64:ad3e8b735603eb87" with GapDirectedLanguageChains.vocabulary
