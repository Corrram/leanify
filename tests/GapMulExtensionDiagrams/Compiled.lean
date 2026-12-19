import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commuting diagrams of extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulExtensionDiagrams/article.tex --lean tests/GapMulExtensionDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulExtensionDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulExtensionDiagrams "article.tex" "fnv1a64:02f651be5b069eb2" with GapMulExtensionDiagrams.vocabulary
