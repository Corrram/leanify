import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Direct limit inclusions of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleDirectLimitInclusions/article.tex --lean tests/GapModuleDirectLimitInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleDirectLimitInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleDirectLimitInclusions "article.tex" "fnv1a64:31c7cefebecd3710" with GapModuleDirectLimitInclusions.vocabulary
