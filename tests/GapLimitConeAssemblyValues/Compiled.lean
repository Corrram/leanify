import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The self comparison of a chosen limit.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitConeAssemblyValues/article.tex --lean tests/GapLimitConeAssemblyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitConeAssemblyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitConeAssemblyValues "article.tex" "fnv1a64:cb194ecfa7e824df" with GapLimitConeAssemblyValues.vocabulary
