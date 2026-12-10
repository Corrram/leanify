import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (wave 3 of full Mathlib support, 2026-12-10) said through the extended natural numbers (Mathlib `ENat`, `ℕ∞`), a base type of the field `types` with sums, products, order and natural numbers as elements: finite and infinite elements, the natural value of a finite element, the extended cardinality of a set, the extended multiplicity of a divisor, the order of a power series, the extended trailing degree of a polynomial, the height and coheight of an element of an order, and extended distances, diameters, eccentricities, radii, girths and vertex cover numbers of simple graphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortKS3/article.tex --lean tests/GapSortKS3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortKS3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortKS3 "article.tex" "fnv1a64:cb43a237de9e9a20" with GapSortKS3.vocabulary
