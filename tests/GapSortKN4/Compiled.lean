import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (wave 3 of full Mathlib support, 2026-12-10) said through sorts built from types of the article: the disjoint union of two types (Mathlib `Sum`) with the copies of the elements, the disjoint union of two sets and of two multisets, and the left and right parts of a set; finitely supported families (`Finsupp`) with their values, support, single-point families, updates, erasing a point, the part on a set, the disagreement set, the nonzero values and the family of a map supported on a finite set; multi-indices (`σ →₀ ℕ`) with their degree, the unit multi-index and the multinomial coefficient; and polynomials in several variables (`MvPolynomial`) with their coefficients, variables, constant polynomials, monomials, values, total degree, degree in a variable, monomial support, homogeneity, formal partial derivatives and division by a monomial.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortKN4/article.tex --lean tests/GapSortKN4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortKN4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortKN4 "article.tex" "fnv1a64:b6f13f855e0d915b" with GapSortKN4.vocabulary
