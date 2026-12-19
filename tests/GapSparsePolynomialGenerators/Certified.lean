import GapSparsePolynomialGenerators.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSparsePolynomialGenerators.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSparsePolynomialGenerators "article.tex" using GapSparsePolynomialGenerators.Proofs
