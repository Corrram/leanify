import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Preserved multiforks.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreservedMultiforks/article.tex --lean tests/GapPreservedMultiforks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreservedMultiforks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreservedMultiforks "article.tex" "fnv1a64:69d31e15c3c44ce2" with GapPreservedMultiforks.vocabulary
