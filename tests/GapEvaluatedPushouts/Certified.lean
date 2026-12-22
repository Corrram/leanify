import GapEvaluatedPushouts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapEvaluatedPushouts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapEvaluatedPushouts "article.tex" using GapEvaluatedPushouts.Proofs
