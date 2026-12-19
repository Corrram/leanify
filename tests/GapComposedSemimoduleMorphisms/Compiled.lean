import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying maps of semimodule morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapComposedSemimoduleMorphisms/article.tex --lean tests/GapComposedSemimoduleMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComposedSemimoduleMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComposedSemimoduleMorphisms "article.tex" "fnv1a64:9569960fd8d552a4" with GapComposedSemimoduleMorphisms.vocabulary
