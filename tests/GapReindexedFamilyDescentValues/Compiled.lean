import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent after reindexing an effective epimorphic family.
Regenerate the pin with

    lake exe leanify prepare tests/GapReindexedFamilyDescentValues/article.tex --lean tests/GapReindexedFamilyDescentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReindexedFamilyDescentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReindexedFamilyDescentValues "article.tex" "fnv1a64:d5a1712dc1ec2a89" with GapReindexedFamilyDescentValues.vocabulary
