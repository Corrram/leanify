import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reflection in the projective doubling formula.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveDblOrdinateFormulas/article.tex --lean tests/GapProjectiveDblOrdinateFormulas/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveDblOrdinateFormulas.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveDblOrdinateFormulas "article.tex" "fnv1a64:3212542165d0ba56" with GapProjectiveDblOrdinateFormulas.vocabulary
