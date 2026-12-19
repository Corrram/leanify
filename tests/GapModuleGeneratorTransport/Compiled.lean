import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting generators of module sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleGeneratorTransport/article.tex --lean tests/GapModuleGeneratorTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleGeneratorTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleGeneratorTransport "article.tex" "fnv1a64:ea5752751ba90be7" with GapModuleGeneratorTransport.vocabulary
