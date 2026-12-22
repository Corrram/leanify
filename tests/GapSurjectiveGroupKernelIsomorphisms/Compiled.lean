import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first isomorphism theorem for surjective group homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapSurjectiveGroupKernelIsomorphisms/article.tex --lean tests/GapSurjectiveGroupKernelIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSurjectiveGroupKernelIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSurjectiveGroupKernelIsomorphisms "article.tex" "fnv1a64:61320d72ea161ab5" with GapSurjectiveGroupKernelIsomorphisms.vocabulary
