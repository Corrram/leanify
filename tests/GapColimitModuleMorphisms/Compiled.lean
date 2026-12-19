import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Induced maps of filtered module colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitModuleMorphisms/article.tex --lean tests/GapColimitModuleMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitModuleMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitModuleMorphisms "article.tex" "fnv1a64:7f3c18f8e333a02d" with GapColimitModuleMorphisms.vocabulary
