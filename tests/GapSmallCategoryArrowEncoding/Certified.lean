import GapSmallCategoryArrowEncoding.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSmallCategoryArrowEncoding.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSmallCategoryArrowEncoding "article.tex" using GapSmallCategoryArrowEncoding.Proofs
