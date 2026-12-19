import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Injective presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectivePresentationSequences/article.tex --lean tests/GapInjectivePresentationSequences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectivePresentationSequences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectivePresentationSequences "article.tex" "fnv1a64:5db7833fa64dcb81" with GapInjectivePresentationSequences.vocabulary
