import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Vertical composition and identities of strong transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxStrongComponents/article.tex --lean tests/GapOplaxStrongComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxStrongComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxStrongComponents "article.tex" "fnv1a64:5a430385e51ab044" with GapOplaxStrongComponents.vocabulary
