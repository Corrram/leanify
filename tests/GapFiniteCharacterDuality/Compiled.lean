import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Character duality for finite abelian groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteCharacterDuality/article.tex --lean tests/GapFiniteCharacterDuality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteCharacterDuality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteCharacterDuality "article.tex" "fnv1a64:20febb473e88b653" with GapFiniteCharacterDuality.vocabulary
