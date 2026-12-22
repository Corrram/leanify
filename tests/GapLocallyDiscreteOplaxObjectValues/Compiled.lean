import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The object map of the locally discrete oplax functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocallyDiscreteOplaxObjectValues/article.tex --lean tests/GapLocallyDiscreteOplaxObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocallyDiscreteOplaxObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocallyDiscreteOplaxObjectValues "article.tex" "fnv1a64:b296582670937f4e" with GapLocallyDiscreteOplaxObjectValues.vocabulary
