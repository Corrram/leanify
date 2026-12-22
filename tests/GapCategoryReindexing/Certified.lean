import GapCategoryReindexing.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategoryReindexing.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategoryReindexing "article.tex" using GapCategoryReindexing.Proofs
