import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (wave 3 of full Mathlib support, 2026-12-10) said through power series in several variables (Mathlib `MvPowerSeries`), a sort built from two types of the article: coefficients, the constant coefficient, the variables, constant and monomial power series, polynomials as power series, power series in one variable in a variable, substitution, truncations, homogeneous and weighted homogeneous components, rescaling, expansion, inverses over a field, formal partial derivatives, the Gauss norm and restricted power series.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortKS1/article.tex --lean tests/GapSortKS1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortKS1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortKS1 "article.tex" "fnv1a64:6225791326f7a2ff" with GapSortKS1.vocabulary
