import GapSplicedComplexes.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSplicedComplexes.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSplicedComplexes "article.tex" using GapSplicedComplexes.Proofs
