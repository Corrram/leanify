import GapUnblockJB844.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB844.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB844 "article.tex" using GapUnblockJB844.Proofs
