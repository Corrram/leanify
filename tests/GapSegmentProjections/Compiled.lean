import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Principal segments and block sizes.
Regenerate the pin with

    lake exe leanify prepare tests/GapSegmentProjections/article.tex --lean tests/GapSegmentProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSegmentProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSegmentProjections "article.tex" "fnv1a64:2535d4184f864746" with GapSegmentProjections.vocabulary
