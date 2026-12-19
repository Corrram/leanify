import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport in finitely generated modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedFiniteModuleIsomorphisms/article.tex --lean tests/GapMarkedFiniteModuleIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedFiniteModuleIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedFiniteModuleIsomorphisms "article.tex" "fnv1a64:2ee1cd9006bbc8e7" with GapMarkedFiniteModuleIsomorphisms.vocabulary
