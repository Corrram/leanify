import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (full Mathlib support, agent OZ, checkpoint 1): classes of morphisms stable under base change, cobase change, limits and colimits, pullbacks and pushouts along and against a class, normal and strong monomorphisms and epimorphisms, split and weak equalizers, weak pullbacks and kernels, van Kampen and universal colimits, equifibered transformations, biproduct projections and inclusions, and the associators, unitors and braidings of products, coproducts, biproducts, pullbacks and pushouts.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatOZ4/article.tex --lean tests/GapCatOZ4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatOZ4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatOZ4 "article.tex" "fnv1a64:1d6ef2fb3936082b" with GapCatOZ4.vocabulary
