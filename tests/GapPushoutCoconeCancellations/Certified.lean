import GapPushoutCoconeCancellations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPushoutCoconeCancellations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPushoutCoconeCancellations "article.tex" using GapPushoutCoconeCancellations.Proofs
