import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of the coequalizer structure of an effective relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapEffectiveRelationCoequalizerValues/article.tex --lean tests/GapEffectiveRelationCoequalizerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEffectiveRelationCoequalizerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEffectiveRelationCoequalizerValues "article.tex" "fnv1a64:68ec29c5e6c668e6" with GapEffectiveRelationCoequalizerValues.vocabulary
