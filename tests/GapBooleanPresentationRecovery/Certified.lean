import GapBooleanPresentationRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBooleanPresentationRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBooleanPresentationRecovery "article.tex" using GapBooleanPresentationRecovery.Proofs
