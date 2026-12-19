import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pulling back presheafs of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafModuleInverseImages/article.tex --lean tests/GapPresheafModuleInverseImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafModuleInverseImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafModuleInverseImages "article.tex" "fnv1a64:f81555c19033b901" with GapPresheafModuleInverseImages.vocabulary
