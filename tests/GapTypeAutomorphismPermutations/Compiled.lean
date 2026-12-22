import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Automorphisms of types.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypeAutomorphismPermutations/article.tex --lean tests/GapTypeAutomorphismPermutations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypeAutomorphismPermutations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypeAutomorphismPermutations "article.tex" "fnv1a64:4e8b077f0cdf747b" with GapTypeAutomorphismPermutations.vocabulary
