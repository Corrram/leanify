import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left unit of oplax transformations between lax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxFunctorOplaxLeftUnitorComponents/article.tex --lean tests/GapLaxFunctorOplaxLeftUnitorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxFunctorOplaxLeftUnitorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxFunctorOplaxLeftUnitorComponents "article.tex" "fnv1a64:68f1a9f10847f0f5" with GapLaxFunctorOplaxLeftUnitorComponents.vocabulary
