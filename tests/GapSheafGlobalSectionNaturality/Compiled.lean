import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the correspondence with global sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafGlobalSectionNaturality/article.tex --lean tests/GapSheafGlobalSectionNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafGlobalSectionNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafGlobalSectionNaturality "article.tex" "fnv1a64:21ac776ed6c48d52" with GapSheafGlobalSectionNaturality.vocabulary
