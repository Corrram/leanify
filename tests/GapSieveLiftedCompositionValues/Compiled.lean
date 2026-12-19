import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The lifted representable map into a sieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapSieveLiftedCompositionValues/article.tex --lean tests/GapSieveLiftedCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSieveLiftedCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSieveLiftedCompositionValues "article.tex" "fnv1a64:317056a14c20fff5" with GapSieveLiftedCompositionValues.vocabulary
