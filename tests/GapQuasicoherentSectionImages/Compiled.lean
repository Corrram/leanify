import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of generators on open slices.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuasicoherentSectionImages/article.tex --lean tests/GapQuasicoherentSectionImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuasicoherentSectionImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuasicoherentSectionImages "article.tex" "fnv1a64:8acf5f63497c9147" with GapQuasicoherentSectionImages.vocabulary
