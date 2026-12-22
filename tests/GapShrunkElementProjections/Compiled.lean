import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Shrinking the Yoneda representation preserves the base object.
Regenerate the pin with

    lake exe leanify prepare tests/GapShrunkElementProjections/article.tex --lean tests/GapShrunkElementProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShrunkElementProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShrunkElementProjections "article.tex" "fnv1a64:8cc64f1cb543d440" with GapShrunkElementProjections.vocabulary
