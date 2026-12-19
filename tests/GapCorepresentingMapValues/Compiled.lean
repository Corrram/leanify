import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The corepresenting isomorphism on a morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapCorepresentingMapValues/article.tex --lean tests/GapCorepresentingMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCorepresentingMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCorepresentingMapValues "article.tex" "fnv1a64:3d72a280c62e11df" with GapCorepresentingMapValues.vocabulary
