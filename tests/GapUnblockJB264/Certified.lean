import GapUnblockJB264.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB264.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB264 "article.tex" using GapUnblockJB264.Proofs
