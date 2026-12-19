import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The presieve induced by a member of a hypercover family.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecoverPresieveMembership/article.tex --lean tests/GapPrecoverPresieveMembership/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecoverPresieveMembership.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecoverPresieveMembership "article.tex" "fnv1a64:b58a9004fd1b81e9" with GapPrecoverPresieveMembership.vocabulary
