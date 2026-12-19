import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Frobenius images of bases and specialization in one variable.
Regenerate the pin with

    lake exe leanify prepare tests/GapSeparableGenerationData/article.tex --lean tests/GapSeparableGenerationData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSeparableGenerationData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSeparableGenerationData "article.tex" "fnv1a64:f8ab0101683cfc0f" with GapSeparableGenerationData.vocabulary
