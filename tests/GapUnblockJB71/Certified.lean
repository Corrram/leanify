import GapUnblockJB71.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB71.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB71 "article.tex" using GapUnblockJB71.Proofs
