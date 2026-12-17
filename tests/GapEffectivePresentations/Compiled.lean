import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Effective presentations relative to a functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapEffectivePresentations/article.tex --lean tests/GapEffectivePresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEffectivePresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEffectivePresentations "article.tex" "fnv1a64:007a6bd9191bc53d" with GapEffectivePresentations.vocabulary
