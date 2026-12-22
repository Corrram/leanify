import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bundling an inverting functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapInvertingFunctorBundleValues/article.tex --lean tests/GapInvertingFunctorBundleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInvertingFunctorBundleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInvertingFunctorBundleValues "article.tex" "fnv1a64:2516b5b61df42bc6" with GapInvertingFunctorBundleValues.vocabulary
