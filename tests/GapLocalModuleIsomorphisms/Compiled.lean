import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms assembled from compatible maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalModuleIsomorphisms/article.tex --lean tests/GapLocalModuleIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalModuleIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalModuleIsomorphisms "article.tex" "fnv1a64:1115f31b9a21b107" with GapLocalModuleIsomorphisms.vocabulary
