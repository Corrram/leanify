import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a functorial family of submonoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubmonoidFunctorComponent/article.tex --lean tests/GapSubmonoidFunctorComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubmonoidFunctorComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubmonoidFunctorComponent "article.tex" "fnv1a64:65675b974ab988ce" with GapSubmonoidFunctorComponent.vocabulary
