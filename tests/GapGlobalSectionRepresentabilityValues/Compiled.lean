import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The naturality of the representation of global sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapGlobalSectionRepresentabilityValues/article.tex --lean tests/GapGlobalSectionRepresentabilityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGlobalSectionRepresentabilityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGlobalSectionRepresentabilityValues "article.tex" "fnv1a64:84aea758586de363" with GapGlobalSectionRepresentabilityValues.vocabulary
