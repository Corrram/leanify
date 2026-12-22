import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of relative closures.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativeClosures/article.tex --lean tests/GapRelativeClosures/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativeClosures.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativeClosures "article.tex" "fnv1a64:ac5f57d0cecfaf17" with GapRelativeClosures.vocabulary
