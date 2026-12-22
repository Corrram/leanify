import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inversion of the isomorphism assembled from inverse arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapInversePairAssemblyValues/article.tex --lean tests/GapInversePairAssemblyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInversePairAssemblyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInversePairAssemblyValues "article.tex" "fnv1a64:fb443a73d0b151ff" with GapInversePairAssemblyValues.vocabulary
