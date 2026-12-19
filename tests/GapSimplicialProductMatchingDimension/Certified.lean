import GapSimplicialProductMatchingDimension.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSimplicialProductMatchingDimension.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSimplicialProductMatchingDimension "article.tex" using GapSimplicialProductMatchingDimension.Proofs
