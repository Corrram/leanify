import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composing with identity homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightArrowIdentityHomotopies/article.tex --lean tests/GapRightArrowIdentityHomotopies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightArrowIdentityHomotopies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightArrowIdentityHomotopies "article.tex" "fnv1a64:bd04779788e2937b" with GapRightArrowIdentityHomotopies.vocabulary
