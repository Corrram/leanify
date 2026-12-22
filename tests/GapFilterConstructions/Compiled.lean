import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Filters of images and iterated limits.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilterConstructions/article.tex --lean tests/GapFilterConstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilterConstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilterConstructions "article.tex" "fnv1a64:9c7c54d678013f41" with GapFilterConstructions.vocabulary
