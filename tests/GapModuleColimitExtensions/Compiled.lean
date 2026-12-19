import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps out of filtered module colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleColimitExtensions/article.tex --lean tests/GapModuleColimitExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleColimitExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleColimitExtensions "article.tex" "fnv1a64:ea8b9de904403b30" with GapModuleColimitExtensions.vocabulary
