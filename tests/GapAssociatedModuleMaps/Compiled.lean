import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sheafifying maps of module presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapAssociatedModuleMaps/article.tex --lean tests/GapAssociatedModuleMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAssociatedModuleMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAssociatedModuleMaps "article.tex" "fnv1a64:0d21f64012f7d3bd" with GapAssociatedModuleMaps.vocabulary
