import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restrictions of the component glued from local presheaf morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafHomDescentComponentValues/article.tex --lean tests/GapPresheafHomDescentComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafHomDescentComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafHomDescentComponentValues "article.tex" "fnv1a64:97c1e4a66a32f610" with GapPresheafHomDescentComponentValues.vocabulary
