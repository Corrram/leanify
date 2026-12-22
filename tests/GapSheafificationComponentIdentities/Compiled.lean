import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The sheafification comparison at a sheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafificationComponentIdentities/article.tex --lean tests/GapSheafificationComponentIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafificationComponentIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafificationComponentIdentities "article.tex" "fnv1a64:86bc4fb94b3115c8" with GapSheafificationComponentIdentities.vocabulary
