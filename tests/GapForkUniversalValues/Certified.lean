import GapForkUniversalValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapForkUniversalValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapForkUniversalValues "article.tex" using GapForkUniversalValues.Proofs
