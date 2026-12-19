import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms of finitely generated modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteModuleIsomorphisms/article.tex --lean tests/GapFiniteModuleIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteModuleIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteModuleIsomorphisms "article.tex" "fnv1a64:3e4af25b8e3a7f90" with GapFiniteModuleIsomorphisms.vocabulary
