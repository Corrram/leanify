import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagonal elements of bifunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapBifunctorElements/article.tex --lean tests/GapBifunctorElements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBifunctorElements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBifunctorElements "article.tex" "fnv1a64:8dac79d606a195ea" with GapBifunctorElements.vocabulary
