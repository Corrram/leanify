import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localization of module sheaves on affine schemes.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizingModuleSheaves/article.tex --lean tests/GapLocalizingModuleSheaves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizingModuleSheaves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizingModuleSheaves "article.tex" "fnv1a64:4264cf05366c1a6e" with GapLocalizingModuleSheaves.vocabulary
