import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presentations by projective and injective objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapObjectPresentations/article.tex --lean tests/GapObjectPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapObjectPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapObjectPresentations "article.tex" "fnv1a64:0b13ce07d4a0e331" with GapObjectPresentations.vocabulary
