import GapPushoutDescent.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPushoutDescent.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPushoutDescent "article.tex" using GapPushoutDescent.Proofs
