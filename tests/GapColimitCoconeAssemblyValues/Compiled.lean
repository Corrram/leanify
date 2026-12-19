import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The self comparison of a chosen colimit.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitCoconeAssemblyValues/article.tex --lean tests/GapColimitCoconeAssemblyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitCoconeAssemblyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitCoconeAssemblyValues "article.tex" "fnv1a64:01cd23fb3985c105" with GapColimitCoconeAssemblyValues.vocabulary
