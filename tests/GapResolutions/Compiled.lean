import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projective and injective resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapResolutions/article.tex --lean tests/GapResolutions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResolutions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResolutions "article.tex" "fnv1a64:371aa034a5f6977f" with GapResolutions.vocabulary
