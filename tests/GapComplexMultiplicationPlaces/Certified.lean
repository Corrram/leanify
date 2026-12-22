import GapComplexMultiplicationPlaces.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapComplexMultiplicationPlaces.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapComplexMultiplicationPlaces "article.tex" using GapComplexMultiplicationPlaces.Proofs
