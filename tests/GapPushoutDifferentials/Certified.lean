import GapPushoutDifferentials.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPushoutDifferentials.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPushoutDifferentials "article.tex" using GapPushoutDifferentials.Proofs
