import GapUnblockJB184.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB184.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB184 "article.tex" using GapUnblockJB184.Proofs
