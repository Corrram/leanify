import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The cocone comparison after postcomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionCoconeWhiskerValues/article.tex --lean tests/GapLeftExtensionCoconeWhiskerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionCoconeWhiskerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionCoconeWhiskerValues "article.tex" "fnv1a64:384eda5a889a1e52" with GapLeftExtensionCoconeWhiskerValues.vocabulary
