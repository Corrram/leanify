import GapUnblockJB873.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB873.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB873 "article.tex" using GapUnblockJB873.Proofs
