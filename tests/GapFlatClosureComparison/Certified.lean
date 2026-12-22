import GapFlatClosureComparison.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFlatClosureComparison.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFlatClosureComparison "article.tex" using GapFlatClosureComparison.Proofs
