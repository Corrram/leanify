import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The lifted representing isomorphism on a morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentableUniversalLiftValues/article.tex --lean tests/GapRepresentableUniversalLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentableUniversalLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentableUniversalLiftValues "article.tex" "fnv1a64:4f4eb4d20aec86ff" with GapRepresentableUniversalLiftValues.vocabulary
