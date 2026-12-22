import GapAdjoinedInitialDefaultValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdjoinedInitialDefaultValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdjoinedInitialDefaultValues "article.tex" using GapAdjoinedInitialDefaultValues.Proofs
