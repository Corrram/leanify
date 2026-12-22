import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricted comma objects and domains of partial adjoints.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedSources/article.tex --lean tests/GapRestrictedSources/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedSources.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedSources "article.tex" "fnv1a64:83ba5f74758590cb" with GapRestrictedSources.vocabulary
