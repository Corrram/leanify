import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of morphisms of lax monoidal functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxMonoidalArrowComponents/article.tex --lean tests/GapLaxMonoidalArrowComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxMonoidalArrowComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxMonoidalArrowComponents "article.tex" "fnv1a64:9e066cbcc60d9b02" with GapLaxMonoidalArrowComponents.vocabulary
