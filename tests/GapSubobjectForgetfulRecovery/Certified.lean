import GapSubobjectForgetfulRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSubobjectForgetfulRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSubobjectForgetfulRecovery "article.tex" using GapSubobjectForgetfulRecovery.Proofs
