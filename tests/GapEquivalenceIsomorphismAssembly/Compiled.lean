import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An equivalence of categories with its two natural isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivalenceIsomorphismAssembly/article.tex --lean tests/GapEquivalenceIsomorphismAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivalenceIsomorphismAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivalenceIsomorphismAssembly "article.tex" "fnv1a64:baf93cba8cbadbc1" with GapEquivalenceIsomorphismAssembly.vocabulary
