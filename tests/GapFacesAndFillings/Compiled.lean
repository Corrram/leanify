import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Faces, fillings and focused lines.
Regenerate the pin with

    lake exe leanify prepare tests/GapFacesAndFillings/article.tex --lean tests/GapFacesAndFillings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFacesAndFillings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFacesAndFillings "article.tex" "fnv1a64:097be796b3d33e08" with GapFacesAndFillings.vocabulary
