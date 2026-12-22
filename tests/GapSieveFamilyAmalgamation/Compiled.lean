import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): When a section amalgamates the family attached to a sieve morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapSieveFamilyAmalgamation/article.tex --lean tests/GapSieveFamilyAmalgamation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSieveFamilyAmalgamation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSieveFamilyAmalgamation "article.tex" "fnv1a64:8b32e9f79f434e5a" with GapSieveFamilyAmalgamation.vocabulary
