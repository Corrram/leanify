import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Embeddings in towers of intermediate fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedFieldImages/article.tex --lean tests/GapNestedFieldImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedFieldImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedFieldImages "article.tex" "fnv1a64:f476dae50fdd6788" with GapNestedFieldImages.vocabulary
