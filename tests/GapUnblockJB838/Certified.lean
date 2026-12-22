import GapUnblockJB838.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB838.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB838 "article.tex" using GapUnblockJB838.Proofs
