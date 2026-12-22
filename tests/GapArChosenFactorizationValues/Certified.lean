import GapArChosenFactorizationValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapArChosenFactorizationValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapArChosenFactorizationValues "article.tex" using GapArChosenFactorizationValues.Proofs
