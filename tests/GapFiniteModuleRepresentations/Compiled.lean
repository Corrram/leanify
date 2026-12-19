import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presentations of finitely generated modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteModuleRepresentations/article.tex --lean tests/GapFiniteModuleRepresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteModuleRepresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteModuleRepresentations "article.tex" "fnv1a64:8e094ddd49e7aef3" with GapFiniteModuleRepresentations.vocabulary
