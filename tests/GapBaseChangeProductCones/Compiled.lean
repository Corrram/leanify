import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products after extension of scalars.
Regenerate the pin with

    lake exe leanify prepare tests/GapBaseChangeProductCones/article.tex --lean tests/GapBaseChangeProductCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBaseChangeProductCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBaseChangeProductCones "article.tex" "fnv1a64:8a2d7f37526dda47" with GapBaseChangeProductCones.vocabulary
