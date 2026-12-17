import GapSortJF61.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF61.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF61 "article.tex" using GapSortJF61.Proofs
