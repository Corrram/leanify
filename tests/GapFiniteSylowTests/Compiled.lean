import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recognizing Sylow subgroups.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteSylowTests/article.tex --lean tests/GapFiniteSylowTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteSylowTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteSylowTests "article.tex" "fnv1a64:475535dab2126494" with GapFiniteSylowTests.vocabulary
