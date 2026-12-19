import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing direct limit constructions.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleStageClasses/article.tex --lean tests/GapModuleStageClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleStageClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleStageClasses "article.tex" "fnv1a64:40ae510bb0460b54" with GapModuleStageClasses.vocabulary
