import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition on fibers of presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSitePointMorphismsOnFibers/article.tex --lean tests/GapSitePointMorphismsOnFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSitePointMorphismsOnFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSitePointMorphismsOnFibers "article.tex" "fnv1a64:9aed544b7a9efb73" with GapSitePointMorphismsOnFibers.vocabulary
