import GapLimitStages.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLimitStages.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLimitStages "article.tex" using GapLimitStages.Proofs
