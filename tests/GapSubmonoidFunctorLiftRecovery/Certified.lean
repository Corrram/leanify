import GapSubmonoidFunctorLiftRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSubmonoidFunctorLiftRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSubmonoidFunctorLiftRecovery "article.tex" using GapSubmonoidFunctorLiftRecovery.Proofs
