import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The lifted corepresenting isomorphism on a morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapCorepresentableUniversalLiftValues/article.tex --lean tests/GapCorepresentableUniversalLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCorepresentableUniversalLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCorepresentableUniversalLiftValues "article.tex" "fnv1a64:ef1ca8706ceba521" with GapCorepresentableUniversalLiftValues.vocabulary
