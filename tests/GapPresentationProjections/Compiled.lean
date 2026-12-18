import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps of extensions and presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentationProjections/article.tex --lean tests/GapPresentationProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentationProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentationProjections "article.tex" "fnv1a64:994b7acf47e31418" with GapPresentationProjections.vocabulary
