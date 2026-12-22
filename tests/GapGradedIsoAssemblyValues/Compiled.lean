import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Componentwise assembly of graded isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedIsoAssemblyValues/article.tex --lean tests/GapGradedIsoAssemblyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedIsoAssemblyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedIsoAssemblyValues "article.tex" "fnv1a64:0ae351a1221d3b8d" with GapGradedIsoAssemblyValues.vocabulary
