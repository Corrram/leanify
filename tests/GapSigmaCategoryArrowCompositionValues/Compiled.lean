import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of two arrows in a single summand.
Regenerate the pin with

    lake exe leanify prepare tests/GapSigmaCategoryArrowCompositionValues/article.tex --lean tests/GapSigmaCategoryArrowCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSigmaCategoryArrowCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSigmaCategoryArrowCompositionValues "article.tex" "fnv1a64:2cfbe8cd8320b369" with GapSigmaCategoryArrowCompositionValues.vocabulary
