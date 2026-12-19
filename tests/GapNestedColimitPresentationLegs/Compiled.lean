import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The cocone legs of a nested colimit presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedColimitPresentationLegs/article.tex --lean tests/GapNestedColimitPresentationLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedColimitPresentationLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedColimitPresentationLegs "article.tex" "fnv1a64:b1ff5b06b63ce968" with GapNestedColimitPresentationLegs.vocabulary
