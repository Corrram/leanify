import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentationTowers/article.tex --lean tests/GapPresentationTowers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentationTowers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentationTowers "article.tex" "fnv1a64:d2aec3faa7b8d1d5" with GapPresentationTowers.vocabulary
