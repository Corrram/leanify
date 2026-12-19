import GapPullbackPushforwardAdjunction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPullbackPushforwardAdjunction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPullbackPushforwardAdjunction "article.tex" using GapPullbackPushforwardAdjunction.Proofs
