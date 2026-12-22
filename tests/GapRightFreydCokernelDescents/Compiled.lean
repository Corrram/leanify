import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cokernels in the right Freyd category.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightFreydCokernelDescents/article.tex --lean tests/GapRightFreydCokernelDescents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightFreydCokernelDescents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightFreydCokernelDescents "article.tex" "fnv1a64:2b556ae0f097a1c2" with GapRightFreydCokernelDescents.vocabulary
