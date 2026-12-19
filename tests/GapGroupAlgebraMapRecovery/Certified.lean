import GapGroupAlgebraMapRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGroupAlgebraMapRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGroupAlgebraMapRecovery "article.tex" using GapGroupAlgebraMapRecovery.Proofs
