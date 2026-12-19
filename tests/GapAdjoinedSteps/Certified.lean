import GapAdjoinedSteps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdjoinedSteps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdjoinedSteps "article.tex" using GapAdjoinedSteps.Proofs
