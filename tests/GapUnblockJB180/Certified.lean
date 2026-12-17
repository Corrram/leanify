import GapUnblockJB180.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB180.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB180 "article.tex" using GapUnblockJB180.Proofs
