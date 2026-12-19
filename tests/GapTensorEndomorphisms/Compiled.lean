import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Endomorphisms on tensor factors.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorEndomorphisms/article.tex --lean tests/GapTensorEndomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorEndomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorEndomorphisms "article.tex" "fnv1a64:ec9d7a69e3f42040" with GapTensorEndomorphisms.vocabulary
