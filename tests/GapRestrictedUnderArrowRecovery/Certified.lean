import GapRestrictedUnderArrowRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRestrictedUnderArrowRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRestrictedUnderArrowRecovery "article.tex" using GapRestrictedUnderArrowRecovery.Proofs
