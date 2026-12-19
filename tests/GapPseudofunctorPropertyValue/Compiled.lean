import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of an object property in a fiber of a category valued pseudofunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudofunctorPropertyValue/article.tex --lean tests/GapPseudofunctorPropertyValue/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudofunctorPropertyValue.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudofunctorPropertyValue "article.tex" "fnv1a64:c61752a48593e93e" with GapPseudofunctorPropertyValue.vocabulary
