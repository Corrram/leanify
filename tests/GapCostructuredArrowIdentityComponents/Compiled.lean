import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity comparison for costructured arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredArrowIdentityComponents/article.tex --lean tests/GapCostructuredArrowIdentityComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredArrowIdentityComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredArrowIdentityComponents "article.tex" "fnv1a64:17856b5d930df8d4" with GapCostructuredArrowIdentityComponents.vocabulary
