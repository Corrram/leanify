import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition through the linear Yoneda embeddings.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearYonedaComposition/article.tex --lean tests/GapLinearYonedaComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearYonedaComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearYonedaComposition "article.tex" "fnv1a64:5491f9fa05c060a1" with GapLinearYonedaComposition.vocabulary
