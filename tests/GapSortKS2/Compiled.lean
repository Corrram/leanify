import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (wave 3 of full Mathlib support, 2026-12-10) said through the extended nonnegative real numbers `[0,\infty]` (Mathlib `ENNReal`), a base type of the field `types` with its notation (`\infty`, sums, products, order, nonnegative real numbers as elements): the real value of an element, Hölder conjugate exponents, the measure of a set, measures with a density, integrals and averages of maps into `[0,\infty]`, the extended variance, extended norms, distances, diameters, balls, distances to a set, Hausdorff distances and separations.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortKS2/article.tex --lean tests/GapSortKS2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortKS2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortKS2 "article.tex" "fnv1a64:9e4d3c841877dd31" with GapSortKS2.vocabulary
