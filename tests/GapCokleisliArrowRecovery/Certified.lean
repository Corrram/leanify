import GapCokleisliArrowRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCokleisliArrowRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCokleisliArrowRecovery "article.tex" using GapCokleisliArrowRecovery.Proofs
