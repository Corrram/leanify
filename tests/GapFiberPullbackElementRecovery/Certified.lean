import GapFiberPullbackElementRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiberPullbackElementRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiberPullbackElementRecovery "article.tex" using GapFiberPullbackElementRecovery.Proofs
