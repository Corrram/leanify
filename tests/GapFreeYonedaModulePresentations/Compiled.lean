import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free presentations of module presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeYonedaModulePresentations/article.tex --lean tests/GapFreeYonedaModulePresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeYonedaModulePresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeYonedaModulePresentations "article.tex" "fnv1a64:e3f5c725fcbf8f98" with GapFreeYonedaModulePresentations.vocabulary
