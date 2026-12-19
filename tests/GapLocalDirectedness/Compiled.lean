import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Common antecedents.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalDirectedness/article.tex --lean tests/GapLocalDirectedness/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalDirectedness.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalDirectedness "article.tex" "fnv1a64:0c4dffcb214479b5" with GapLocalDirectedness.vocabulary
