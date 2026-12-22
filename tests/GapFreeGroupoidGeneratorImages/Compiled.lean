import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The induced groupoid functor on generating arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupoidGeneratorImages/article.tex --lean tests/GapFreeGroupoidGeneratorImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupoidGeneratorImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupoidGeneratorImages "article.tex" "fnv1a64:7c478af03676e89c" with GapFreeGroupoidGeneratorImages.vocabulary
